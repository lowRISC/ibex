#!/usr/bin/env python3
"""Get the riscv_dv functional coverage results."""

# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

import sys
import argparse
import pathlib3x as pathlib
import re

from metadata import RegressionMetadata, LockedMetadata
from scripts_lib import run_one
import riscvdv_interface

import logging
logger = logging.getLogger(__name__)


def check_xlm_fcov(log, traces):
    """Xcelium can return zero after a UVM fatal in the trace collector."""
    text = log.read_text()
    for line in text.splitlines():
        if re.search(r'\*(?:E|SE|F),|^\s*UVM_(?:ERROR|FATAL)\b(?!\s*:\s*0+\s*$)', line):
            raise RuntimeError(f'{log}: {line}')
    for severity in ('ERROR', 'FATAL'):
        if re.findall(rf'^UVM_{severity}\s*:\s*(\d+)\s*$', text, re.M) != ['0']:
            raise RuntimeError(f'{log}: missing or repeated UVM_{severity} count')

    # Require one completed record per planned trace, including after a rerun.
    records = re.findall(r'\[([^\[\]]+\.csv)\] : ([1-9]\d*) instructions processed', text)
    if sorted(str(pathlib.Path(p).resolve()) for p, _ in records) != sorted(map(str, traces)):
        raise RuntimeError(f'{log}: processed CSV files differ from the test plan')
    total = sum(int(count) for _, count in records)
    finished = re.findall(r'Finished processing (\d+) trace CSV, (\d+) instructions', text)
    if not total or finished != [(str(len(records)), str(total))]:
        raise RuntimeError(f'{log}: incomplete trace processing')


def _main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--dir-metadata', type=pathlib.Path, required=True)
    args = parser.parse_args()

    with LockedMetadata(args.dir_metadata, __file__) as md:
        md.dir_fcov.mkdir(exist_ok=True, parents=True)
        md.riscvdv_fcov_cmds = [riscvdv_interface.get_cov_cmd(md)]
        md.riscvdv_fcov_stdout = md.dir_fcov/'riscvdv_fcov_stdout.log'

    retcode = run_one(md.verbose, md.riscvdv_fcov_cmds[0], md.riscvdv_fcov_stdout)

    if not retcode and md.simulator == 'xlm':
        traces = [(md.dir_tests / pathlib.Path(p).stem / 'rtl_trace.csv').resolve()
                  for p in md.tests_pickle_files]
        check_xlm_fcov(md.dir_fcov / 'sim_riscv_instr_cov_test_0_0.log', traces)
    return retcode


if __name__ == '__main__':
    sys.exit(_main())
