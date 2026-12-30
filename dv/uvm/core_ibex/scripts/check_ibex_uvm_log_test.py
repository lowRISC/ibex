#!/usr/bin/env python3
# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Grade short simulation logs with check_ibex_uvm_log.

Run from this directory: python3 check_ibex_uvm_log_test.py
"""

import csv
import io
import pathlib
import sys
import tempfile
import unittest

_HERE = pathlib.Path(__file__).resolve().parent
sys.path[:0] = [str(_HERE), str(_HERE.parent / 'riscv_dv_extension')]

from ibex_log_to_trace_csv import check_ibex_uvm_log, _process_ibex_sim_log_fd  # noqa: E402
from test_run_result import Failure_Modes  # noqa: E402

PASS = '--- RISC-V UVM TEST PASSED ---'
FAIL = '--- RISC-V UVM TEST FAILED ---'
SUMMARY = ['--- UVM Report Summary ---', 'UVM_ERROR :    0', 'UVM_FATAL :    0',
           'Number of demoted UVM_ERROR reports  :    0']
ERROR = 'UVM_ERROR @ 7: reporter [CHECK] mismatch'
TIMEOUT = 'UVM_FATAL @ 9: reporter [TIMEOUT] Test failed due to wall-clock timeout. [10s]'


class CheckIbexUvmLogTest(unittest.TestCase):

    def test_operandless_trace(self):
        lines = ('10 1 800001f4 30200073 mret\t\n'
                 '20 2 800001f8 10500073 wfi\n'
                 '30 3 800001fc 00000073 ecall\n'
                 '40 4 80000200 30200073 mret\n')
        for full in (True, False):
            out = io.StringIO()
            self.assertEqual(_process_ibex_sim_log_fd(io.StringIO(lines), out, full), 2)
            rows = csv.DictReader(io.StringIO(out.getvalue()))
            self.assertEqual([(r['pc'], r['instr'], r['operand']) for r in rows],
                             [('800001f4', 'mret', ''), ('800001f8', 'wfi', '')])

    def grade(self, lines):
        with tempfile.TemporaryDirectory() as directory:
            log = pathlib.Path(directory) / 'rtl_sim.log'
            log.write_text('\n'.join(lines) + '\n')
            return check_ibex_uvm_log(str(log))

    def test_pass(self):
        self.assertEqual(self.grade(['UVM_INFO @ 0: start', PASS] + SUMMARY),
                         (True, [], Failure_Modes.NONE))

    def test_nonzero_summary(self):
        for category in ('ERROR', 'FATAL'):
            with self.subTest(category=category):
                self.assertFalse(self.grade([PASS, f'UVM_{category} : 1'])[0])

    def test_no_banner(self):
        self.assertFalse(self.grade(['UVM_INFO @ 0: start'])[0])

    def test_error_before_pass(self):
        passed, extract, mode = self.grade([ERROR, PASS] + SUMMARY)
        self.assertFalse(passed)
        self.assertEqual(mode, Failure_Modes.LOG_ERROR)
        self.assertIn('[E] 1: ' + ERROR, extract)

    def test_error_after_pass(self):
        self.assertFalse(self.grade([PASS] + SUMMARY + [ERROR])[0])

    def test_simulator_errors(self):
        for line in ['xmsim: *E,EILLEN: Sampled value is an illegal value.',
                     'xmsim: *SE,EILLCT: illegal coverage bin sampled',
                     'xmsim: *F,INTERR: internal error']:
            with self.subTest(line=line):
                self.assertFalse(self.grade([line, PASS] + SUMMARY)[0])

    def test_fail_banner_only(self):
        passed, extract, mode = self.grade(['UVM_INFO @ 0: start', FAIL] + SUMMARY)
        self.assertFalse(passed)
        self.assertEqual(mode, Failure_Modes.LOG_ERROR)
        self.assertIn('[E] 2: ' + FAIL, extract)

    def test_pass_then_fail_banner(self):
        self.assertFalse(self.grade([PASS, FAIL] + SUMMARY)[0])

    def test_first_failure_kept(self):
        passed, extract, mode = self.grade([TIMEOUT, ERROR, FAIL] + SUMMARY)
        self.assertFalse(passed)
        self.assertEqual(mode, Failure_Modes.TIMEOUT)
        self.assertIn('[E] 1: ' + TIMEOUT, extract)


if __name__ == '__main__':
    unittest.main()
