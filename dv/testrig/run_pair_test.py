#!/usr/bin/env python3
# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
"""Grade recorded logs with run_pair.py's verdict, without starting a simulator or generator."""

import contextlib
import io
import sys
import tempfile
from unittest.mock import patch

import run_pair

GEN_PASS = "+++ OK, passed 1 test.\nNo Failure.\n"
GEN_GROUPS = ("arith -- Arithmetic Verification:\n+++ OK, passed 100 tests.\n"
              "mem -- Memory Verification:\n+++ OK, passed 100 tests.\n")
GEN_IRQ = ('*** Failed! Falsified (after 1 test)\nFailed assert "external interrupt has priority"\n'
           'Failure.\n')
SB = "UVM_ERROR sb.sv(190) @ 1: scoreboard [ibex_dii_scoreboard.report_mismatch]"
ARM = ("UVM_INFO sb.sv(212) @ 1: scoreboard [sb] +dii_sb_corrupt: retirement 3: corrupted rd of "
       "pc=0x80000080 insn=0x00700193")
ERR = (f"{SB} retirement 3 pc=0x80000080 insn=0x00700193: rd data (x3): rtl=0x00000006 "
       "model=0x00000007")
CAUSE = (f"{SB} retirement 5 pc=0x80000004 insn=0x34202373: rd data (x6): rtl=0x80000007 "
         "model=0x8000000b")
MASK = "UVM_INFO seq.sv(100) @ 0: sequencer [seq] +dii_irq_mask_external: RTL MEIE masked"
RELEASE = "UVM_INFO seq.sv(110) @ 9: sequencer [seq] +dii_irq_mask_external: released"
MUTATE = ("UVM_INFO drv.sv(279) @ 1: driver [drv] +dii_irq_mutate: swap request 1, channel 1: "
          "lines 0x00000080, model told 0x00000800")
ENTRY = (f"{SB} retirement 4 pc=0x80000000 insn=0x00000013: interrupt vector: rtl=0x8000001c "
         "model=0x8000002c")
FLIP = ("[tb] +dii_intg_corrupt=1: flipped data_rdata_intg bit 0 of load response 1 "
        "(addr 0x80000098)")
ALERT = ("UVM_ERROR tb.sv(580) @ 5: reporter [NoAlertsTriggered] core alert raised: minor=0 "
         "major_internal=0 major_bus=1")
TRAP = f"{SB} retirement 7 pc=0x80000098 insn=0x0182a383: trap: rtl=1 model=0"
SUPPRESSED = f"{SB} retirement 6 pc=0x80000094 insn=0x0402a383: rd addr: rtl=x0 model=x7"
NMI = (f"{SB} retirement 7 pc=0x80000000 insn=0x0252b823: interrupt entry: rtl=1 Sail=0 "
       "pending=0x00000000")
DRIVE = "[tb] +rvfi_x_trap=2: rvfi trap driven X at 100"
XREP = "UVM_ERROR mon.sv(120) @ 105: monitor [RVFI_X] pc=0x80000084: X/Z in trap"


def summary(mismatches, errors, irqs=0):
    return (f"UVM_INFO sb.sv(260) @ 9: scoreboard [sb] ibex_dii_scoreboard: 6 instructions "
            f"compared, {irqs} interrupts taken, {mismatches} mismatches\n"
            f"UVM_ERROR :    {errors}\nUVM_FATAL :    0\n")


def grade(sim, gen=GEN_PASS, expected=None, sim_rc=0, gen_rc=0, err="", cases=None):
    """Run run_pair.main with the two processes replaced by recorded output."""
    class Process:
        def __init__(self, cmd, **kw):
            self.rc = gen_rc if cmd[-1] == "vengine" else sim_rc
            kw["stdout"].write(gen if cmd[-1] == "vengine" else sim)
            if cmd[-1] != "vengine":
                kw["stderr"].write(err)

        def wait(self, **kw):
            return self.rc

        def poll(self):
            return self.rc

    args = ["run_pair.py", "--port", "10001"] + (["--expect", expected] if expected else []) + \
        (["--cases", str(cases)] if cases else [])
    with tempfile.TemporaryDirectory() as tmp, contextlib.chdir(tmp), \
            patch.object(sys, "argv", args), \
            patch.object(run_pair, "listening", side_effect=[False, True]), \
            patch.object(run_pair.subprocess, "Popen", Process), \
            contextlib.redirect_stdout(io.StringIO()):
        try:
            run_pair.main()
            return True
        except SystemExit:
            return False


def rd(*errors, rc=0, mismatches=None):
    count = sum(e.startswith(SB) for e in errors) if mismatches is None else mismatches
    return grade("\n".join((ARM, *errors, summary(count, len(errors)))), expected="rd", sim_rc=rc)


def irq(*extra, released=True):
    lines = (MASK, CAUSE, *extra) + ((RELEASE,) if released else ())
    errors = 1 + sum(e.startswith("UVM_ERROR") for e in extra)
    mismatches = 1 + sum(e.startswith(SB) for e in extra)
    return grade("\n".join((*lines, summary(mismatches, errors, 1))), GEN_IRQ, "rtl-meie", gen_rc=2)


def bus(*lines):
    errors = sum(line.startswith("UVM_ERROR") for line in lines)
    mismatches = sum(line.startswith(SB) for line in lines)
    return grade("\n".join((*lines, summary(mismatches, errors))), expected="alert-bus")


def xtrap(*lines):
    errors = sum(line.startswith("UVM_ERROR") for line in lines)
    mismatches = sum(line.startswith(SB) for line in lines)
    return grade("\n".join((*lines, summary(mismatches, errors))), expected="x-trap")


CASES = [
    ("positive replay", grade(summary(0, 0)), True),
    ("positive replay, simulator failure", grade(summary(0, 0), sim_rc=2), False),
    ("positive replay with an unrelated error",
     grade("UVM_ERROR x.sv(1) @ 1: env [alerts] unexpected alert\n" + summary(0, 1)), False),
    ("intended register failure", rd(ERR), True),
    ("same PC at another retirement", rd(ERR.replace("retirement 3", "retirement 9")), False),
    ("different PC, same retirement", rd(ERR.replace("80000080", "80000084")), False),
    ("privilege failure in place of the register failure",
     rd(ERR.split("rd data")[0] + "privilege: rtl=0 model=3"), False),
    ("unrelated alert plus the register failure",
     rd("UVM_ERROR x.sv(1) @ 1: env [alerts] unexpected alert", ERR), False),
    ("unexplained simulator status 17", rd(ERR, rc=17), False),
    ("printed and counted mismatches disagree", rd(ERR, mismatches=2), False),
    ("intended interrupt cause", irq(), True),
    ("release error followed by the completion text",
     irq("UVM_ERROR seq.sv(104) @ 8: sequencer [seq] Could not release path"), False),
    ("release error without the completion text", irq(released=False), False),
    ("interrupt mutation", grade("\n".join((MUTATE, ENTRY, summary(1, 1, 1))), GEN_PASS,
                                 "irq-swap"), True),
    ("bus alert after the integrity flip", bus(FLIP, ALERT, SUPPRESSED, NMI), True),
    ("integrity flip without the alert", bus(FLIP, SUPPRESSED, NMI), False),
    ("minor alert in place of the bus alert",
     bus(FLIP, ALERT.replace("minor=0", "minor=1"), SUPPRESSED, NMI), False),
    ("bus alert before the integrity flip", bus(ALERT, FLIP, SUPPRESSED, NMI), False),
    ("trap in place of the suppressed write", bus(FLIP, ALERT, TRAP, NMI), False),
    ("suppressed write without the internal interrupt", bus(FLIP, ALERT, SUPPRESSED), False),
    ("mismatch before the interrupt mutation",
     grade("\n".join((ENTRY, MUTATE, summary(1, 1, 1))), GEN_PASS, "irq-swap"), False),
    ("model print on stderr", grade(summary(0, 0), err="[cheriot-sail] step 3: trap loop\n"),
     True),
    ("simulator error on stderr",
     grade(summary(0, 0), err="xmsim: *E,ASRTST (tb.sv,10): assertion failed\n"), False),
    ("unknown trap reported", xtrap(DRIVE, XREP), True),
    ("unknown trap not reported", xtrap(DRIVE), False),
    ("unknown-value report names another field", xtrap(DRIVE, XREP + " rd_wdata"), False),
    ("unknown-value report in a positive replay", grade("\n".join((XREP, summary(0, 1)))), False),
    ("unknown trap plus a scoreboard mismatch", xtrap(DRIVE, XREP, TRAP), False),
    ("every generator group passed its cases", grade(summary(0, 0), GEN_GROUPS, cases=100), True),
    ("a generator group passed fewer cases",
     grade(summary(0, 0), GEN_GROUPS.replace("100 tests.\nmem", "37 tests.\nmem"), cases=100),
     False),
    ("a generator group cut off before its result",
     grade(summary(0, 0), GEN_GROUPS + "csr -- Zicsr Extension Verification:\n", cases=100), False),
    ("no generator group started", grade(summary(0, 0), cases=100), False),
]

if __name__ == "__main__":
    wrong = [name for name, actual, wanted in CASES if actual != wanted]
    for name, actual, wanted in CASES:
        print("OK   " if actual == wanted else "WRONG", name, "accepted" if actual else "rejected")
    sys.exit(1 if wrong else 0)
