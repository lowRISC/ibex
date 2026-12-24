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


# The first scoreboard message a corrupted field must produce, at the corrupted retirement
# (+dii_sb_corrupt_field; ibex_sail_rvfi_cmp::maybe_corrupt).
FIELD_MISMATCH = {
    "rd": ("rd data (", "cap rd data ("),
    "pc": ("next pc:",),
    "trap": ("trap:",),
    "mem": ("mem wdata:",),
    "insn": ("insn:",),
    "intr": ("interrupt entry:",),
    "mode": ("privilege:",),
    "rdtag": ("rd tag (", "cap rd tag ("),
    "wtag": ("mem wtag:",),
}
# What a mutated interrupt request can first disagree on: whether, where and why the core entered.
IRQ_MISMATCH = ("interrupt entry:", "interrupt vector:", "rd data (", "cap rd data (")
# The RTL MEIE control's cause: csrr x6, mcause reads timer on the core and external in Sail.
MCAUSE_READ = "insn=0x34202373: rd data (x6): rtl=0x80000007 model=0x8000000b"
# The bus-integrity control's alert (core_ibex_testrig_tb_top NoAlertsTriggered_A).
BUS_ALERT = "[NoAlertsTriggered] core alert raised: minor=0 major_internal=0 major_bus=1"
# The four-state control's error (ibex_rvfi_monitor::check_known).
RVFI_X = "[RVFI_X] pc=0x"
# The errors a control may raise besides scoreboard mismatches.
ALLOWED = {"alert-bus": BUS_ALERT, "x-trap": RVFI_X}
MISMATCH = re.compile(r"\] retirement (\d+) pc=0x([0-9a-fA-F]{8}) insn=0x[0-9a-fA-F]{8}: (.*)$")


def check_log(log, sim_rc, allowed=None, err=""):
    """Reject anything but a completed run whose every error is a counted scoreboard mismatch.

    Both simulators exit with status 0 once the UVM run completes, with or without UVM errors, so
    any other status is a process failure. Returns the summaries, the mismatches as
    (offset, retirement, PC, message) and the errors containing `allowed` as (offset, line).
    The simulator's stderr (err) is kept apart so that model prints cannot split a report line.
    """
    if sim_rc:
        raise SystemExit(f"simulator exited with status {sim_rc}")
    if re.search(r"^\s*(?:xmsim|xrun): \*(?:E|F|SE),", log + "\n" + err, re.M):
        raise SystemExit("simulator reported an assertion or runtime error")
    if any(text in log + err for text in ("never applied", "No dii_ack")):
        raise SystemExit("the requested stimulus was not applied")
    if not re.search(r"^\s*UVM_FATAL\s*:\s*0\s*$", log, re.M):
        raise SystemExit("UVM_FATAL count was nonzero or missing")
    count = re.search(r"^\s*UVM_ERROR\s*:\s*(\d+)\s*$", log, re.M)
    errors = list(re.finditer(r"^UVM_ERROR (?!\s*:).*$", log, re.M))
    if not count or int(count.group(1)) != len(errors):
        raise SystemExit("UVM_ERROR count missing or not matching the printed errors")
    mismatches, extra = [], []
    for error in errors:
        found = MISMATCH.search(error.group(0))
        if not found and allowed and allowed in error.group(0):
            extra.append((error.start(), error.group(0)))
            continue
        if not found:
            raise SystemExit(f"error that is not a scoreboard mismatch: {error.group(0)[:200]}")
        mismatches.append((error.start(), int(found.group(1)), found.group(2).lower(),
                           found.group(3)))
    scores = re.findall(r"(\d+) instructions compared, \d+ interrupts taken, (\d+) mismatches",
                        log)
    if not scores or any(int(n) == 0 for n, _ in scores):
        raise SystemExit("missing retirement comparisons")
    if sum(int(k) for _, k in scores) != len(mismatches):
        raise SystemExit("scoreboard mismatch count does not match the printed mismatches")
    return scores, mismatches, extra


def verify_bus_alert(log, mismatches, alerts):
    flipped = re.findall(r"^\[tb\] \+dii_intg_corrupt=\d+: flipped data_rdata_intg", log, re.M)
    at = log.find("+dii_intg_corrupt=")
    if len(flipped) != 1 or len(alerts) != 1 or alerts[0][0] < at:
        raise SystemExit("no single bus alert after the single integrity flip")
    # Ibex suppresses the faulted load's write, then takes the load integrity error internal
    # interrupt (mcause 0xFFFFFFE0, exception_interrupts.rst), which Sail does not model.
    if (len(mismatches) < 2 or mismatches[0][0] < at
            or not re.match(r"rd addr: rtl=x0 model=x[1-9]", mismatches[0][3])):
        raise SystemExit("first mismatch is not the faulted load's suppressed write")
    entry = next(m for m in mismatches if m[1] != mismatches[0][1])
    if entry[1] != mismatches[0][1] + 1 or not entry[3].startswith("interrupt entry: rtl=1"):
        raise SystemExit("the faulted load is not followed by the internal interrupt")
    print("bus integrity control detected: major bus alert, suppressed write, internal interrupt")


def verify_x_trap(log, mismatches, reports):
    driven = re.findall(r"^\[tb\] \+rvfi_x_trap=\d+: rvfi trap driven X", log, re.M)
    at = log.find("+rvfi_x_trap=")
    if len(driven) != 1 or len(reports) != 1 or reports[0][0] < at:
        raise SystemExit("no single unknown-value report after the single X on trap")
    if not reports[0][1].endswith("X/Z in trap"):
        raise SystemExit(f"unknown-value report names other fields: {reports[0][1][:200]}")
    if mismatches:
        raise SystemExit("scoreboard mismatch in the four-state control")
    print("four-state control detected: the X on trap was reported before conversion")


def vector_shift(msg):
    """A PC the external vector moves by 0x10 from the timer's (vectored mode: (11 - 7) * 4)."""
    found = re.match(r"(?:interrupt vector|instruction PC|next pc): rtl=0x([0-9a-f]{8}) "
                     r"model=0x([0-9a-f]{8})$", msg)
    return bool(found) and int(found.group(2), 16) - int(found.group(1), 16) == 0x10


def verify_control(log, expected, mismatches):
    if not mismatches:
        raise SystemExit("the control produced no scoreboard mismatch")
    first_at, first_ret, first_pc, first_msg = mismatches[0]
    if expected == "rtl-meie":
        armed = log.find("+dii_irq_mask_external: RTL MEIE masked")
        released = log.find("+dii_irq_mask_external: released")
        if not 0 <= armed < first_at or released < 0:
            raise SystemExit("RTL MEIE mask not applied before the mismatch or not released")
        causes = 0
        for at, _, _, msg in mismatches:
            if not armed < at < released:
                raise SystemExit("mismatch outside the masked interval")
            if MCAUSE_READ in log[at:log.find("\n", at)]:
                causes += 1
            elif not vector_shift(msg):
                raise SystemExit(f"mismatch other than the interrupt cause: {msg}")
        if not causes:
            raise SystemExit("missing timer/external cause mismatch")
        print("RTL MEIE control detected: RTL took timer, Sail took external; mask released")
        return
    if expected.startswith("irq-"):
        kind = re.escape(expected.removeprefix("irq-"))
        injected = re.search(rf"\+dii_irq_mutate: {kind} request (\d+), channel", log)
        if not injected or injected.start() >= first_at:
            raise SystemExit("first mismatch did not follow the requested interrupt mutation")
        if not first_msg.startswith(IRQ_MISMATCH):
            raise SystemExit(f"first mismatch is not about the interrupt: {first_msg}")
        print(f"{expected} control detected at retirement {first_ret}")
        return
    corrupted = re.findall(
        r"\+dii_sb_corrupt: retirement (\d+): corrupted (\w+) of pc=0x([0-9a-fA-F]{8})", log)
    if len(corrupted) != 1 or corrupted[0][1] != expected:
        raise SystemExit(f"no single {expected} corruption was reported")
    target = int(corrupted[0][0])
    if (first_ret != target or first_pc != corrupted[0][2].lower()
            or not first_msg.startswith(FIELD_MISMATCH[expected])):
        raise SystemExit(f"first mismatch is not the {expected} of retirement {target}: "
                         f"retirement {first_ret}: {first_msg}")
    for _, ret, _, msg in mismatches:
        if ret != target:
            raise SystemExit(f"mismatch at retirement {ret}, outside the corrupted {target}: {msg}")
    print(f"{expected} control detected at retirement {target}")


def verify_generators(genlog, cases):
    """Every test group the generator started passed exactly the requested number of cases."""
    parts = re.split(r"^(\S+) -- [^\n]*:$", genlog, flags=re.M)[1:]
    if not parts:
        raise SystemExit("generator started no test group")
    for name, body in zip(parts[0::2], parts[1::2]):
        if not re.search(rf"^\+\+\+ OK, passed {cases} tests?\b", body, re.M):
            raise SystemExit(f"generator group {name} did not pass {cases} cases")
    print(f"{len(parts) // 2} generator groups passed {cases} cases each")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sim", choices=("xlm", "vlt"), default="xlm")
    parser.add_argument("--port", required=True, type=int)
    parser.add_argument("--timeout", type=int, default=600)
    parser.add_argument("--expect",
                        help="scoreboard field, irq-swap/irq-drop, rtl-meie, alert-bus or x-trap "
                             "control")
    parser.add_argument("--cases", type=int,
                        help="cases each generator group must pass (generator runs only)")
    args = parser.parse_args()
    if listening(args.port):
        parser.error(f"port {args.port} already has a listener")
    build = Path("build")
    build.mkdir(exist_ok=True)
    out = Path(tempfile.mkdtemp(prefix="replay-", dir=build)).resolve()
    print(f"TestRIG logs in {out}", flush=True)
    sim = generator = None
    try:
        with (out / "sim.log").open("w") as simlog, (out / "sim.err").open("w") as simerr, \
                (out / "generator.log").open("w") as genlog:
            env = dict(os.environ, TESTRIG_RUN_LOG=str(out / "xrun.log"))
            sim = subprocess.Popen(["make", f"run-{args.sim}"], env=env, stdout=simlog,
                                   stderr=simerr, start_new_session=True)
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
        err = (out / "sim.err").read_text(errors="replace")
        genlog = (out / "generator.log").read_text(errors="replace")
        if args.expect == "rtl-meie":
            failed = re.findall(r'Failed assert "([^"]+)"', genlog)
            if (not generator_rc or set(failed) != {"external interrupt has priority"}
                    or "*** Failed! Falsified (after 1 test)" not in genlog
                    or "Exception" in genlog or "Failure." not in genlog):
                raise SystemExit("generator did not catch the expected external-priority failure")
        elif generator_rc or not re.search(r"\+\+\+ OK, passed [1-9]\d* tests?\.", genlog):
            raise SystemExit("generator failed or completed no cases")
        scores, mismatches, extra = check_log(log, sim_rc, ALLOWED.get(args.expect), err)
        if args.expect == "alert-bus":
            verify_bus_alert(log, mismatches, extra)
            return
        if args.expect == "x-trap":
            verify_x_trap(log, mismatches, extra)
            return
        if args.expect:
            verify_control(log, args.expect, mismatches)
            return
        if mismatches:
            raise SystemExit("scoreboard mismatch")
        if args.cases:
            verify_generators(genlog, args.cases)
        print(f"{scores[-1][0]} retirements compared, zero mismatches")
    except subprocess.TimeoutExpired:
        raise SystemExit("simulator or generator timed out")
    finally:
        stop_group(generator)
        stop_group(sim)


if __name__ == "__main__":
    main()
