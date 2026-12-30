# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
#
# pmpcfg writes under MML = 1 with the code entry in PMP entry 1 (variant 1 of 5, see
# pmp_region_wr_exec.inc).

#include "riscv_test.h"
#include "test_macros.h"

#define WR_EXEC_CODE_REGION 1
#include "pmp_region_wr_exec.inc"
