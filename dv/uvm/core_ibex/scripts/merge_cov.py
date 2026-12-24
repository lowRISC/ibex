#!/usr/bin/env python3
"""Helper-scripts to merge coverage databases across multiple tests."""

# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0


import argparse
import logging
import os
import re
import shutil
import sys
import pathlib3x as pathlib
from typing import Dict, List, Optional, Set

from metadata import RegressionMetadata, LockedMetadata
from setup_imports import _OT_LOWRISC_IP
from scripts_lib import run_one


def xlm_inputs(md: RegressionMetadata) -> Set[pathlib.Path]:
    """Merge this test plan and its trace collector, never a previous merge."""
    tests = [pathlib.Path(p).stem for p in md.tests_pickle_files]
    if not tests or len(set(tests)) != len(tests):
        raise RuntimeError('Empty or repeated test in the Xcelium coverage plan')
    dirs = [md.dir_tests / test / 'coverage' / test for test in tests]

    # riscv-dv picks a new seed for its own run. Other seeds in the same
    # output directory belong to older invocations of the collector.
    log = md.dir_fcov / 'sim_riscv_instr_cov_test_0_0.log'
    names = re.findall(r'^[ \t]*-covtest[ \t]+(\S+)', log.read_text(), re.M)
    if len(names) != 1 or not re.fullmatch(r'riscv_instr_cov_test_0\.\d+', names[0]):
        raise RuntimeError(f'{log}: expected one riscv-dv coverage test')
    dirs.append(md.dir_fcov / 'default' / names[0])

    inputs = set()
    for directory in dirs:
        dbs = list(directory.glob('*.ucd'))
        if len(dbs) != 1 or not dbs[0].is_file() or not dbs[0].stat().st_size:
            raise RuntimeError(f'{directory}: expected one nonempty UCD')
        inputs.add(dbs[0])
    return inputs


def merge_cov_vcs(md: RegressionMetadata, cov_dirs: Set[pathlib.Path]) -> int:
    cmd = (['urg', '-full64',
            '-format', 'both',
            '-dbname', str(md.dir_cov/'merged.vdb'),
            '-report', str(md.dir_cov/'report'),
            '-log', str(md.dir_cov/'merge.log'),
            '-dir'] +
           [str(cov_dir) for cov_dir in list(cov_dirs)])

    with LockedMetadata(md.dir_metadata, __file__) as md:
        md.cov_merge_log = md.dir_cov / 'merge.log'
        md.cov_merge_stdout = md.dir_cov / 'merge.log.stdout'
        md.cov_merge_cmds = [cmd]

    with open(md.cov_merge_stdout, 'wb') as fd:
        logging.info("Generating merged coverage directory")
        return run_one(md.verbose, cmd, redirect_stdstreams=fd)

COLLECTOR_DROP = ('Block coverage of source run not merged with block coverage of target run - '
                  'Mismatch in coverage configuration file command(s) - '
                  'Primary: "set_statement_scoring" Secondary: None')


def collector_block_drops(text: str, collectors: Set[str]) -> List[str]:
    """List the collector runs whose block coverage IMC dropped; any other drop is an error.

    riscv-dv builds its trace collector without the code-coverage configuration."""
    drops, prev = [], ''
    for line in text.splitlines():
        line = line.strip()
        if line.startswith('imc: '):
            line = line[len('imc: '):]
        if line.startswith('*W,WEMBL1:'):
            run = re.fullmatch(r'\*I,MERGL2:\s+(/\S+):', prev)
            if (line[len('*W,WEMBL1:'):].strip().rstrip('.') != COLLECTOR_DROP or
                    not run or run.group(1) not in collectors):
                raise RuntimeError(f'Unexpected dropped coverage: {line}')
            drops.append(run.group(1))
        prev = line
    return drops


def run_imc(verbose: bool, cmd: List[str], log: pathlib.Path, stdout: pathlib.Path,
            env: Dict[str, str], collectors: Optional[Set[str]] = None) -> int:
    """IMC can exit zero after a Tcl error or an incomplete coverage merge."""
    # A failed invocation must not reuse the preceding invocation's clean log.
    log.unlink(missing_ok=True)
    with open(stdout, 'wb') as fd:
        ret = run_one(verbose=verbose, cmd=cmd, redirect_stdstreams=fd, env=env)
    if ret:
        return ret
    if not log.is_file() or not log.stat().st_size:
        raise RuntimeError(f'{log}: IMC returned success without a nonempty log')
    expected_drops = 0
    if collectors is not None:
        texts = [path.read_text(errors='replace') for path in (log, stdout)]
        drops = [collector_block_drops(text, collectors) for text in texts]
        totals = re.findall(r'^(?:imc: )?Total items not merged\s*:\s*(\d+)\s*$', texts[0], re.M)
        if drops[1] not in ([], drops[0]) or totals != [str(len(drops[0]))]:
            raise RuntimeError(f'{log}: dropped items {totals} do not match {drops}')
        expected_drops = len(drops[0])
    # An empty runfile can report zero drops and still produce no database.
    for path in (log, stdout):
        for line in path.read_text(errors='replace').splitlines():
            items = re.search(r'Total items not merged\s*:\s*(\d+)', line)
            if (re.search(r'\*(?:SE|E|F),\w+', line) or
                    re.search(r'IBEX_WAIVER_NOT_APPLIED:|vrefine_bad_rules_checksum|Error type:\s*ORPHAN', line) or
                    'No Simulation coverage databases found in the runs' in line or
                    re.search(r'Total runs not considered during target model creation\s*:\s*[1-9]', line) or
                    re.search(r'Total runs not merged\s*:\s*[1-9]\d*', line) or
                    (items and int(items.group(1)) != expected_drops)):
                raise RuntimeError(f'{path}: {line.strip()}')
    return 0


def merge_cov_xlm(md: RegressionMetadata, cov_dbs: Set[pathlib.Path]) -> int:
    """Merge xcelium-generated coverage using the OT scripts.

    The vendored-in OpenTitan IP contains .tcl scripts that can merge xcelium
    coverage using the Cadence 'imc' Integrated-Metrics-Centre tool.
    """
    xcelium_scripts = _OT_LOWRISC_IP/'dv/tools/xcelium'

    imc_cmd = ["imc", "-64bit", "-licqueue"]

    # Update the metadata file with the commands we're about to run
    with LockedMetadata(md.dir_metadata, __file__) as md:

        md.cov_merge_db_list = md.dir_cov / 'cov_db_runfile'
        md.cov_merge_log = md.dir_cov / 'merge.log'
        md.cov_merge_stdout = md.dir_cov / 'merge.log.stdout'
        md.cov_merge_cmds = [(imc_cmd + ["-exec", str(xcelium_scripts/"cov_merge.tcl"),
                                         "-logfile", str(md.dir_cov/'merge.log')])]

        md.cov_report_log = md.dir_cov / 'report.log'
        md.cov_report_stdout = md.dir_cov / 'report.log.stdout'
        md.cov_report_cmds = [(imc_cmd + ["-load", str(md.dir_cov_merged),
                                          "-init", str(md.ibex_dv_root/"waivers"/"coverage_waivers_xlm.tcl"),
                                          "-exec", str(xcelium_scripts/"cov_report.tcl"),
                                          "-logfile", str(md.dir_cov/'report.log')])]


    xlm_cov_dirs = {
        'cov_merge_db_dir': str(md.dir_cov_merged),
        'cov_report_dir': str(md.dir_cov_report),
        # The Tcl script prints a directory glob even in runfile mode. Give
        # it a nonempty label so its foreach loop defines the variable.
        'cov_db_dirs': '(runfile)',
        'cov_db_runfile': str(md.cov_merge_db_list),
        "DUT_TOP": md.dut_cov_rtl_path
    }
    xlm_env = os.environ.copy()
    xlm_env.update(xlm_cov_dirs)
    logging.info(f"xlm_cov_dirs : {xlm_cov_dirs}")

    # Dump the list of databases to a file, which will be read by the .tcl script
    # (This prevents the argument list from getting too long when using lots of iterations)
    # IMC takes the primary scoring configuration from the first database.
    # Use RTL before trace-only coverage, independently of Python set order.
    runs = sorted({d.parent for d in cov_dbs},
                  key=lambda path: (md.dir_tests not in path.parents, path))
    with open(md.cov_merge_db_list, 'w') as fd:
        for run in runs:
            print(run, file=fd)

    # First do the merge
    md.dir_cov_merged.mkdir(exist_ok=True, parents=True)
    merge_ret = run_imc(md.verbose, md.cov_merge_cmds[0], md.cov_merge_log,
                        md.cov_merge_stdout, xlm_env,
                        collectors={str(r) for r in runs if md.dir_tests not in r.parents})
    if merge_ret:
        return merge_ret

    # The merge uses the runfile, but the Tcl script writes its placeholder
    # glob to runs.txt. Rank the exact same inputs that IMC just merged.
    shutil.copyfile(md.cov_merge_db_list, md.dir_cov_merged / 'runs.txt')

    # Then do the reporting
    os.makedirs(md.dir_cov_report, exist_ok=True)
    return run_imc(md.verbose, md.cov_report_cmds[0], md.cov_report_log,
                   md.cov_report_stdout, xlm_env)


def main():
    '''Entry point when run as a script'''
    parser = argparse.ArgumentParser()
    parser.add_argument('--dir-metadata', type=pathlib.Path, required=True)
    args = parser.parse_args()
    md = RegressionMetadata.construct_from_metadata_dir(args.dir_metadata)

    md.dir_cov.mkdir(exist_ok=True, parents=True)
    if md.simulator == 'xlm':
        return merge_cov_xlm(md, xlm_inputs(md))
    if md.simulator == 'vcs':
        databases = set(md.dir_run.glob('**/test.vdb'))
        if not databases:
            raise RuntimeError('No VCS coverage databases found')
        return merge_cov_vcs(md, databases)
    raise ValueError(f'Unsupported simulator for merging coverage: {md.simulator}')


if __name__ == '__main__':
    try:
        sys.exit(main())
    except RuntimeError as err:
        sys.stderr.write('Error: {}\n'.format(err))
        sys.exit(1)
