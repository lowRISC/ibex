# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Require complete IMC output as well as a successful process exit."""

import unittest
from unittest.mock import patch
from contextlib import nullcontext
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace

from merge_cov import merge_cov_xlm, run_imc


class ImcTest(unittest.TestCase):
    def test_imc_stage_failure(self):
        for failed_stage in ('merge', 'report', None):
            with self.subTest(stage=failed_stage), TemporaryDirectory() as tmp:
                root = Path(tmp)
                md = SimpleNamespace(dir_cov=root / 'coverage', dir_tests=root / 'tests',
                                     dir_fcov=root / 'coverage/fcov',
                                     dir_cov_merged=root / 'coverage/merged',
                                     dir_cov_report=root / 'coverage/report',
                                     dir_metadata=root, ibex_dv_root=root,
                                     dut_cov_rtl_path='ibex_top', verbose=False)
                md.dir_cov.mkdir()
                calls = []

                def fake_run(**kwargs):
                    log = Path(kwargs['cmd'][kwargs['cmd'].index('-logfile') + 1])
                    calls.append(log.stem)
                    log.write_text('imc: *E,TCLERR: failed\n' if log.stem == failed_stage
                                   else 'Total items not merged : 0\n')
                    return 0

                with patch('merge_cov.LockedMetadata', return_value=nullcontext(md)), \
                        patch('merge_cov.run_one', side_effect=fake_run):
                    inputs = {md.dir_tests / 'test.1/coverage/test.1/db.ucd'}
                    if failed_stage:
                        with self.assertRaises(RuntimeError):
                            merge_cov_xlm(md, inputs)
                    else:
                        self.assertEqual(merge_cov_xlm(md, inputs), 0)
                self.assertEqual(calls, ['merge'] if failed_stage == 'merge'
                                 else ['merge', 'report'])

    def test_primary_and_ranking_inputs(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            md = SimpleNamespace(dir_cov=root / 'coverage', dir_tests=root / 'tests',
                                 dir_fcov=root / 'coverage/fcov',
                                 dir_cov_merged=root / 'coverage/merged',
                                 dir_cov_report=root / 'coverage/report', dir_metadata=root,
                                 ibex_dv_root=root, dut_cov_rtl_path='ibex_top', verbose=False)
            md.dir_cov.mkdir()
            expected = [md.dir_tests / 'a.1/coverage/a.1',
                        md.dir_tests / 'b.1/coverage/b.1',
                        md.dir_cov / 'fcov/default/riscv_instr_cov_test_0.1']
            calls = []
            def fake_run(**kwargs):
                log = Path(kwargs['cmd'][kwargs['cmd'].index('-logfile') + 1])
                calls.append(log.stem)
                actual = Path(kwargs['env']['cov_db_runfile']).read_text().splitlines()
                self.assertEqual(actual, list(map(str, expected)))
                if log.stem == 'merge':
                    (md.dir_cov_merged / 'runs.txt').write_text('cov_work/(runfile)/*\n')
                else:
                    self.assertEqual((md.dir_cov_merged / 'runs.txt').read_text().splitlines(), actual)
                log.write_text('Total items not merged : 0\nTotal runs not merged : 0\n')
                return 0
            with patch('merge_cov.LockedMetadata', return_value=nullcontext(md)), \
                    patch('merge_cov.run_one', side_effect=fake_run):
                self.assertEqual(merge_cov_xlm(md, {p / 'db.ucd' for p in expected}), 0)
            self.assertEqual(calls, ['merge', 'report'])

    def test_imc_verdict(self):
        with TemporaryDirectory() as tmp:
            log, stdout = Path(tmp) / 'imc.log', Path(tmp) / 'stdout'
            good = ('Total items not merged : 0\nTotal runs not merged : 0\n'
                    'No Specman coverage databases found in the runs.\n'
                    'Total runs not considered during target model creation: 0\n'
                    'imc: *W,PROGWARN: expected warning\n')

            empty = 'imc: *I,MERGL1: No Simulation coverage databases found in the runs.\n'
            ignored = 'Total runs not considered during target model creation: 1\n'

            def invoke(text, console=b'', rc=0):
                def fake_run(**kwargs):
                    self.assertEqual(kwargs['cmd'], ['imc', '-exec', 'report.tcl'])
                    self.assertEqual(kwargs['env'], {'cov_report_dir': tmp})
                    self.assertTrue(kwargs['verbose'])
                    self.assertFalse(log.exists())
                    if text is not None:
                        log.write_text(text)
                    kwargs['redirect_stdstreams'].write(console)
                    return rc
                with patch('merge_cov.run_one', side_effect=fake_run):
                    return run_imc(True, ['imc', '-exec', 'report.tcl'], log,
                                   stdout, {'cov_report_dir': tmp})

            self.assertEqual(invoke(good), 0)
            self.assertEqual(invoke(None, rc=7), 7)
            for text, console in [(None, b''), ('', b''),
                                  (good + 'imc: *E,EREXCE: covered entity\n', b''),
                                  (good + 'imc: *SE,TCLERR: Tcl failure\n', b''),
                                  (good + 'imc: *F,FAILED: fatal\n', b''),
                                  (empty + good, b''),
                                  (good, empty.encode()),
                                  (good + ignored, b''),
                                  (good + 'Total items not merged : 1\n', b''),
                                  (good + 'Total runs not merged : 12\n', b''),
                                  (good, b'imc: *E,FINFND: missing ranking file\n'),
                                  (good + 'IBEX_WAIVER_NOT_APPLIED: blocks decoder expected 1\n', b''),
                                  (good, b'IBEX_WAIVER_NOT_APPLIED: expr missing\n'),
                                  (good + 'imc: *W,vrefine.vrefine_bad_rules_checksum_for_cmd: invalid\n', b''),
                                  (good + '  Error type: ORPHAN(Reason: UNKNOWN) Entity: decoder/1\n', b'')]:
                log.write_text(good)
                with self.subTest(text=text, console=console):
                    with self.assertRaises(RuntimeError):
                        invoke(text, console)

    def test_collector_block_drop(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            log, stdout = root / 'merge.log', root / 'stdout'
            rtl = f'{root}/tests/a.1/coverage/a.1'
            trace = f'{root}/coverage/fcov/default/riscv_instr_cov_test_0.1'
            other = f'{root}/coverage/fcov/default/riscv_instr_cov_test_0.2'
            why = ('Block coverage of source run not merged with block coverage of target run - '
                   'Mismatch in coverage configuration file command(s) - '
                   'Primary: "set_statement_scoring" Secondary: None.')

            def merge(drop=trace, reason=why, gap='', totals=('1',), prefix='imc: '):
                text = ''.join(f'{prefix}*I,MERGL2:   {run}:\n' +
                               (f'{gap}{prefix}*W,WEMBL1:         {reason}\n' if run == drop else '')
                               for run in (rtl, trace, other))
                return text + ''.join(f'{prefix}Total items not merged : {n}\n' for n in totals)

            def invoke(text, console=''):
                def fake_run(**kwargs):
                    log.write_text(text)
                    kwargs['redirect_stdstreams'].write(console.encode())
                    return 0
                with patch('merge_cov.run_one', side_effect=fake_run):
                    return run_imc(False, ['imc'], log, stdout, {}, collectors={trace})

            self.assertEqual(invoke(merge(), merge(prefix='')), 0)
            self.assertEqual(invoke(merge()), 0)
            self.assertEqual(invoke(merge(drop=None, totals=('0',))), 0)
            for text, console in [(merge(drop=rtl), ''), (merge(drop=other), ''),
                                  (merge(gap='imc: *I,MERGL3:  Data is projected.\n'), ''),
                                  (merge(reason=why.replace('statement', 'toggle')), ''),
                                  (merge(totals=()), ''), (merge(totals=('2',)), ''),
                                  (merge(totals=('0',)), ''), (merge(totals=('1', '1')), ''),
                                  (merge(), merge(drop=rtl, prefix=''))]:
                with self.subTest(text=text, console=console), self.assertRaises(RuntimeError):
                    invoke(text, console)

if __name__ == '__main__':
    unittest.main()
