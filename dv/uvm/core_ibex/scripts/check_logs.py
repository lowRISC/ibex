#!/usr/bin/env python3
"""
Collect all the logfiles for a single test, and check for errors.

Pass/fail criteria is determined by any errors found.
"""

# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

import argparse
import re
import sys
import pathlib3x as pathlib
from typing import List, Optional

from test_entry import read_test_dot_seed
from test_run_result import TestRunResult, Failure_Modes

from spike_log_to_trace_csv import process_spike_sim_log  # type: ignore
from ibex_log_to_trace_csv import (process_ibex_sim_log,  # type: ignore
                                   check_ibex_uvm_log)

import logging
logger = logging.getLogger(__name__)


def compare_test_run(trr: TestRunResult) -> TestRunResult:
    """Compare results for a single run of a single test.

    Use any log-processing scripts available to check for errors.
    """

    # If the test is already marked as TIMEOUT before we check the logs, it must
    # have been killed at a process-level in the run_rtl stage.
    # Don't check the logs at all in this case.
    if (trr.failure_mode == Failure_Modes.TIMEOUT):
        trr.passed = False
        return trr

    # Process the Ibex trace to create a .csv
    # The format is suitable for ingestion by riscv-dv coverage collection
    try:
        logger.debug(f"About to do Log processing: {trr.rtl_trace}")
        process_ibex_sim_log(trr.rtl_trace, trr.dir_test/'rtl_trace.csv')
    except (OSError, RuntimeError) as e:
        trr.passed = False
        trr.failure_mode = Failure_Modes.FILE_ERROR
        trr.failure_message = f"[FAILED]: Processing the ibex trace failed: {e}\n"
        return trr

    # Process the test's UVM log.
    # Report a failure if an issue is seen.
    try:
        logger.debug(f"About to do simulation log processing: {trr.rtl_log}")
        uvm_pass, uvm_log_lines, uvm_failure_mode = check_ibex_uvm_log(trr.rtl_log)
    except IOError as e:
        trr.passed = False
        trr.failure_mode = Failure_Modes.FILE_ERROR
        trr.failure_message = f"[FAILED] Could not open simulation log: {e}\n"
        return trr
    if not uvm_pass:
        # Something was found in the logfile that means we mark this test as failed.
        trr.failure_mode = uvm_failure_mode
        if uvm_failure_mode == Failure_Modes.TIMEOUT:
            # If timeout is detected in the log, it means we ended via the wall-clock
            # timeout within the simulator. This is a graceful timeout, keep coverage etc.
            trr.failure_message = "[FAILURE] Simulation ended gracefully due to timeout " \
                                 f"[{trr.timeout_s}s].\n"
        else:
            # Some other error was detected, UVM_FAILED/fatal etc.
            trr.failure_message = f"\n[FAILED]: error seen in '{trr.rtl_log.name}'\n"
        if uvm_log_lines:
            trr.failure_message += \
                "---------------*LOG-EXTRACT*----------------\n" + \
                "\n".join(uvm_log_lines) + "\n" + \
                "--------------------------------------------\n"
        return trr

    # If we got this far then the test has passed.
    trr.passed = True
    return trr


# The report summary at the end of a UVM log, which repeats the counts of the reports above it
SUMMARY_LINE = re.compile(r'(UVM_(ERROR|FATAL)\s*:\s*\d+|Number of .* reports)')
# Coverage-sampling diagnostics of the simulator, which check_ibex_uvm_log does not fail on either
IGNORED_SIM_ERRORS = ('xmsim: *E,EILLEN',)


def failed_run_errors(rtl_log: pathlib.Path) -> Optional[List[str]]:
    """Return every error report in a run that ended with the failed-test banner, else None.

    The whole log is read, so a report after the banner counts too.
    """
    lines = []
    banners = []
    with open(rtl_log, 'r') as log:
        for line in log:
            line = line.strip()
            if 'RISC-V UVM TEST PASSED' in line or 'RISC-V UVM TEST FAILED' in line:
                banners.append(line)
            elif SUMMARY_LINE.match(line) or line.startswith(IGNORED_SIM_ERRORS):
                continue
            elif any(e in line for e in ('UVM_ERROR', 'UVM_FATAL', 'Error', '*E,', '*SE,', '*F,')):
                lines.append(line)
    if banners != ['--- RISC-V UVM TEST FAILED ---']:
        return None
    return lines


def grade_expected_failure(trr: TestRunResult) -> TestRunResult:
    """Grade a directed test that declares expected_failure.

    Such a test passes only if the simulation completed with the failed-test banner and every
    error it reported, anywhere in the log, matches the declared message as a whole identifier, so
    it cannot pass by failing for another reason. A timeout, a missing or unreadable log, or a run
    that passes is a failure.
    """
    expected = (trr.directed_data or {}).get('expected_failure')
    if not expected:
        return trr
    message = expected['message']
    whole = re.compile(rf'(?<![A-Za-z0-9_])(?:{message})(?![A-Za-z0-9_])')
    if trr.passed:
        trr.passed = False
        trr.failure_mode = Failure_Modes.LOG_ERROR
        trr.failure_message = f"[FAILED]: must fail with '{message}', but passed\n"
        return trr
    if trr.failure_mode != Failure_Modes.LOG_ERROR:
        return trr
    try:
        errors = failed_run_errors(trr.rtl_log)
    except IOError:
        return trr
    if errors and all(whole.search(e) for e in errors):
        logger.info(f"{trr.testdotseed}: failed as declared ({expected['reason']})")
        trr.passed = True
        trr.failure_mode = Failure_Modes.NONE
        trr.failure_message = None
    else:
        trr.passed = False
        trr.failure_message = (trr.failure_message or '') + \
            f"[NOTE]: this test may only fail with '{message}'\n"
    return trr


def _main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument('--dir-metadata',
                        type=pathlib.Path, required=True)
    parser.add_argument('--test-dot-seed',
                        type=read_test_dot_seed, required=True)

    args = parser.parse_args()
    tds = args.test_dot_seed

    trr = TestRunResult.construct_from_metadata_dir(args.dir_metadata, f"{tds[0]}.{tds[1]}")

    trr = compare_test_run(trr)
    trr = grade_expected_failure(trr)
    trr.export(write_yaml=True)

    # Always return 0 (success), even if the test failed. We've successfully
    # generated a comparison log either way and we don't want to stop Make from
    # gathering them all up for us.
    return 0


if __name__ == '__main__':
    sys.exit(_main())
