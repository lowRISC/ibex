# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Exercise the Xcelium report parser and all three coverage outputs."""

import json
import unittest
from datetime import datetime, timezone
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace

from get_fcov import check_xlm_fcov
from merge_cov import xlm_inputs
from ibex_log_to_trace_csv import expand_trace_entry
from report_lib.dvsim_json import output_results_dvsim_json
from report_lib.html import output_results_html
from report_lib.svg import output_results_svg
from report_lib.util import create_cov_summary_dict


class CoverageTest(unittest.TestCase):
    def test_xlm_inputs(self):
        with TemporaryDirectory() as tmp:
            run = Path(tmp)
            md = SimpleNamespace(dir_tests=run / 'tests', dir_fcov=run / 'coverage/fcov',
                                 tests_pickle_files=['a.1.pickle', 'b.2.pickle'])
            trace = 'riscv_instr_cov_test_0.3'
            selected = [md.dir_tests / t / 'coverage' / t for t in ('a.1', 'b.2')]
            selected.append(md.dir_fcov / 'default' / trace)
            stale = [md.dir_tests / 'old.1/coverage/old.1', run / 'coverage/merged',
                     md.dir_fcov / 'default/riscv_instr_cov_test_0.4']
            for directory in selected + stale:
                directory.mkdir(parents=True)
                (directory / 'db.ucd').write_bytes(b'data')
            log = md.dir_fcov / 'sim_riscv_instr_cov_test_0_0.log'
            for names in ([], [trace, trace], ['unrelated']):
                log.write_text(''.join(f'  -covtest {n}\n' for n in names))
                with self.assertRaises(RuntimeError):
                    xlm_inputs(md)
            log.write_text(f'  -covtest {trace}\n')
            self.assertEqual(xlm_inputs(md), {d / 'db.ucd' for d in selected})
            for directory in selected:
                extra = directory / 'extra.ucd'
                extra.write_bytes(b'data')
                with self.assertRaises(RuntimeError):
                    xlm_inputs(md)
                extra.unlink()
                db = directory / 'db.ucd'
                db.write_bytes(b'')
                with self.assertRaises(RuntimeError):
                    xlm_inputs(md)
                db.unlink()
                with self.assertRaises(RuntimeError):
                    xlm_inputs(md)
                db.write_bytes(b'data')

    def test_address_register(self):
        for base, abi in [('c11', 'a1'), ('x11', 'a1'), ('c32', 'c32')]:
            trace = SimpleNamespace(instr='c.sw', binary='c194', pc='800000e8')
            expand_trace_entry(trace, f'x13,0({base})')
            self.assertEqual(trace.operand, f'a3,{abi},0')
        trace = SimpleNamespace(instr='c.swsp', binary='c006', pc='80000122')
        expand_trace_entry(trace, 'x1,0(c2)')
        self.assertEqual(trace.operand, 'ra,sp,0')

    def test_trace_collector(self):
        with TemporaryDirectory() as tmp:
            log = Path(tmp) / 'collector.log'
            trace = Path(tmp).resolve() / 'rtl_trace.csv'
            good = (f'[{trace}] : 99 instructions processed\n'
                    'Finished processing 1 trace CSV, 99 instructions\n'
                    'UVM_ERROR : 0\nUVM_FATAL : 0\n')
            log.write_text(good)
            check_xlm_fcov(log, [trace])
            for bad in (good.replace('CSV, 99', 'CSV, 9'), good.replace('FATAL : 0', 'FATAL : 1'),
                        good.replace('rtl_trace', 'other'), good.split('UVM_FATAL')[0],
                        good + 'UVM_FATAL @ 0: Cannot convert C11 to GPR\n',
                        good + 'xmsim: *E,EXTRA\n', good + good):
                log.write_text(bad)
                with self.assertRaises(RuntimeError):
                    check_xlm_fcov(log, [trace])

    def render(self, code, cg):
        with TemporaryDirectory() as tmp:
            report = Path(tmp) / 'report'
            report.mkdir()
            (report / 'cov_report.txt').write_text(
                'name block covered branch covered statement covered expression covered '
                'toggle covered fsm covered assertion covered\n----\nibex_top ' + code + '\n')
            (report / 'cov_report_cg.txt').write_text(
                'name covergroup average\n----\nmodule_a ' + cg + '\n')
            md = SimpleNamespace(cov_report_log=Path(tmp) / 'cov.log', simulator='xlm', ibex_config='small',
                                 creation_datetime=datetime.now(timezone.utc), git_commit='abc1234')
            summary = create_cov_summary_dict(md)
        tests = {'directed': {'passing': 1, 'failing': 0}}
        html, svg, data = StringIO(), StringIO(), StringIO()
        output_results_html(md, [], tests, summary, html)
        output_results_svg(tests, summary, svg)
        output_results_dvsim_json(md, tests, summary, data)
        self.assertEqual(json.loads(data.getvalue())['block_variant'], md.ibex_config)
        return html.getvalue(), svg.getvalue(), json.loads(data.getvalue())['results']['coverage']

    def test_partial(self):
        html, svg, data = self.render('n/a n/a n/a (0/2) (1/4) (1/2) (2/2)', '75%')
        self.assertEqual(html.count('n/a'), 3)
        self.assertIn('0.0%', html)
        self.assertIn('n/a', svg)
        self.assertIn('75.0%', svg)
        self.assertIsNone(data['block'])
        self.assertEqual(data['expression'], 0)

    def test_no_bins(self):
        html, svg, data = self.render(' '.join(['(0/0)'] * 7), 'n/a')
        self.assertEqual(html.count('n/a'), 8)
        self.assertEqual(svg.count('n/a'), 2)
        self.assertEqual(list(data.values()), [None] * 8)

    def test_full(self):
        html, svg, data = self.render(' '.join(['(1/2)'] * 7), '75%')
        self.assertNotIn('n/a', html)
        self.assertIn('50.0%', svg)
        self.assertIn('75.0%', svg)
        self.assertEqual(data['branch'], 50)
        self.assertEqual(data['covergroup'], 75)


if __name__ == '__main__':
    unittest.main()
