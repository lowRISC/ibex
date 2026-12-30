# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

#include "riscv_test.h"
#include "test_macros.h"

RVTEST_RV32M
RVTEST_CODE_BEGIN
  li   TESTNUM, 2
  la   t0, mtvec_handler
  csrw mtvec, t0
  li   s0, 0x123456ab
  .2byte 0x9c61  # c.zext.b s0
  li   t0, 0xab
  bne  s0, t0, fail
  j    pass

  TEST_PASSFAIL

.balign 256
mtvec_handler:
  j    fail

RVTEST_CODE_END

  .data
RVTEST_DATA_BEGIN
  TEST_DATA
RVTEST_DATA_END
