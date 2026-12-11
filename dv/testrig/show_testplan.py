#!/usr/bin/env python3
# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
"""Render the TestRIG verification plan with the DVSim parser."""

from pathlib import Path
import sys

from dvsim.testplan import Testplan


if __name__ == "__main__":
    directory = Path(__file__).resolve().parent
    plan = Testplan(str(directory / "testrig_testplan.hjson"), directory.parents[1], "testrig")
    plan.write_testplan_doc(sys.stdout)
