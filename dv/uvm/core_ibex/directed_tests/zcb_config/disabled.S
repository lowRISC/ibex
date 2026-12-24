# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

#include "riscv_test.h"
#include "test_macros.h"

# The small configuration has no PMP registers.
#undef INIT_PMP
#define INIT_PMP

RVTEST_RV32M
RVTEST_CODE_BEGIN
  li   TESTNUM, 2
  la   t0, mtvec_handler
  csrw mtvec, t0
  li   s0, 0x123456ab
  li   s1, 0
probe:
  .2byte 0x9c61  # c.zext.b s0
  li   t0, 1
  bne  s1, t0, fail
  li   t0, 0x123456ab
  bne  s0, t0, fail
  j    pass

  TEST_PASSFAIL

.balign 256
mtvec_handler:
  csrr t0, mcause
  li   t1, 2
  bne  t0, t1, fail
  csrr t0, mepc
  la   t1, probe
  bne  t0, t1, fail
  addi s1, s1, 1
  addi t0, t0, 2
  csrw mepc, t0
  mret

RVTEST_CODE_END

  .data
RVTEST_DATA_BEGIN
  TEST_DATA
RVTEST_DATA_END
