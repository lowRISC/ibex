# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# The bench resets the core on the first grant and requires a second
# grant after restart. Check that the earlier CSR write has not survived.

#include "riscv_test.h"
#include "test_macros.h"

RVTEST_RV32M
RVTEST_CODE_BEGIN
  li   TESTNUM, 2
  la   t0, mtvec_handler
  csrw mtvec, t0
  csrr t0, mscratch
  bnez t0, fail
  li   t0, 0x80080000
  csrw mscratch, t0
  sw   t0, 0(t0)
  csrr t1, mscratch
  bne  t0, t1, fail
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
