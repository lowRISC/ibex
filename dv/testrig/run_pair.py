#!/usr/bin/env python3
# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
"""Run one Linux simulator and generator pair and verify the UVM retirement summary."""

import argparse
import os
from pathlib import Path
import re
import signal
import subprocess
import tempfile
import time


def listening(port):
    # Connecting to probe readiness would consume the bench's only client.
    return bool(subprocess.check_output(["ss", "-Htln", f"sport = :{port}"]).strip())


def stop_group(process):
    if process is not None and process.poll() is None:
        os.killpg(process.pid, signal.SIGTERM)
        try:
            process.wait(timeout=5)
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL)
            process.wait()


def verify_control(log, expected, scores):
    mismatch = re.search(r"UVM_ERROR [^\n]*pc=0x([0-9a-fA-F]{8}) insn=0x[0-9a-fA-F]{8}: ", log)
    if not mismatch or not scores or not any(int(n) and int(k) for n, k in scores):
        raise SystemExit("missing scoreboard mismatch or final comparison summary")
    if ("never applied" in log or "No dii_ack" in log
            or re.search(r"^\s*(?:xmsim|xrun): \*(?:E|F|SE),", log, re.M)
            or not re.search(r"^\s*UVM_FATAL\s*:\s*0\s*$", log, re.M)):
        raise SystemExit("control did not complete cleanly")
    if expected == "rtl-meie":
        armed = log.find("+dii_irq_mask_external: RTL MEIE masked")
        released = log.find("+dii_irq_mask_external: released")
        cause = re.search(r"UVM_ERROR [^\n]*insn=0x34202373: rd data \(x6\): rtl=0x80000007 model=0x8000000b", log)
        if not cause or not (0 <= armed < mismatch.start() <= cause.start() < released):
            raise SystemExit("missing timer/external cause mismatch or incomplete RTL control")
        first_line = log[mismatch.start():].splitlines()[0]
        if "interrupt vector:" not in first_line and cause.start() != mismatch.start():
            raise SystemExit("unrelated scoreboard mismatch before interrupt cause")
        print("RTL MEIE control detected: RTL took timer, Sail took external; mask released")
        return
    if expected.startswith("irq-"):
        kind = re.escape(expected.removeprefix("irq-"))
        injected = re.search(rf"\+dii_irq_mutate: {kind} request (\d+), channel", log)
    else:
        injected = re.search(rf"\+dii_sb_corrupt: corrupted {re.escape(expected)} of pc=0x([0-9a-fA-F]{{8}})", log)
        if injected and injected.group(1).lower() != mismatch.group(1).lower():
            raise SystemExit("first mismatch is at a different PC from the injection")
    if not injected or injected.start() >= mismatch.start():
        raise SystemExit("first mismatch did not follow the requested injection")
    print(f"{expected} control detected at PC 0x{mismatch.group(1)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sim", choices=("xlm", "vlt"), default="xlm")
    parser.add_argument("--port", required=True, type=int)
    parser.add_argument("--timeout", type=int, default=600)
    parser.add_argument("--expect", help="scoreboard field, irq-swap/irq-drop or rtl-meie control")
    args = parser.parse_args()
    if listening(args.port):
        parser.error(f"port {args.port} already has a listener")
    build = Path("build")
    build.mkdir(exist_ok=True)
    out = Path(tempfile.mkdtemp(prefix="replay-", dir=build)).resolve()
    print(f"TestRIG logs in {out}", flush=True)
    sim = generator = None
    try:
        with (out / "sim.log").open("w") as simlog, (out / "generator.log").open("w") as genlog:
            env = dict(os.environ, TESTRIG_RUN_LOG=str(out / "xrun.log"))
            sim = subprocess.Popen(["make", f"run-{args.sim}"], env=env, stdout=simlog,
                                   stderr=subprocess.STDOUT, start_new_session=True)
            deadline = time.monotonic() + args.timeout
            while not listening(args.port):
                if sim.poll() is not None or time.monotonic() >= deadline:
                    raise SystemExit("simulator exited or timed out before listening")
                time.sleep(0.2)
            generator = subprocess.Popen(["make", "vengine"], stdin=subprocess.DEVNULL,
                                         stdout=genlog, stderr=subprocess.STDOUT,
                                         start_new_session=True)
            generator_rc = generator.wait(timeout=max(1, deadline - time.monotonic()))
            sim_rc = sim.wait(timeout=max(1, deadline - time.monotonic()))
        log = (out / "sim.log").read_text(errors="replace")
        scores = re.findall(r"(\d+) instructions compared, \d+ interrupts taken, (\d+) mismatches", log)
        genlog = (out / "generator.log").read_text(errors="replace")
        if args.expect == "rtl-meie":
            failed = re.findall(r'Failed assert "([^"]+)"', genlog)
            if (not generator_rc or set(failed) != {"external interrupt has priority"}
                    or "*** Failed! Falsified (after 1 test)" not in genlog
                    or "Exception" in genlog or "Failure." not in genlog):
                raise SystemExit("generator did not catch the expected external-priority failure")
        elif generator_rc or not re.search(r"\+\+\+ OK, passed [1-9]\d* tests?\.", genlog):
            raise SystemExit("generator failed or completed no cases")
        if args.expect:
            verify_control(log, args.expect, scores)
            return
        if sim_rc:
            raise SystemExit(f"simulator exited with status {sim_rc}")
        if not scores or any(int(n) == 0 or int(k) for n, k in scores):
            raise SystemExit("missing retirement comparisons or scoreboard mismatch")
        for severity in ("ERROR", "FATAL"):
            if not re.search(rf"^\s*UVM_{severity}\s*:\s*0\s*$", log, re.M):
                raise SystemExit(f"UVM_{severity} count was nonzero or missing")
        if re.search(r"^\s*(?:xmsim|xrun): \*(?:E|F|SE),", log, re.M):
            raise SystemExit("simulator reported an assertion or runtime error")
        print(f"{scores[-1][0]} retirements compared, zero mismatches")
    except subprocess.TimeoutExpired:
        raise SystemExit("simulator or generator timed out")
    finally:
        stop_group(generator)
        stop_group(sim)


if __name__ == "__main__":
    main()
