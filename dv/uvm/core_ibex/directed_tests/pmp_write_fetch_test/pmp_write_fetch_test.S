# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# Write a different two-instruction function in each of sixteen locked
# RWX regions. Execute it immediately after synchronizing the I-side.

#include "riscv_test.h"
#include "test_macros.h"

RVTEST_RV32M
RVTEST_CODE_BEGIN
  li   TESTNUM, 2
  la   t0, mtvec_handler
  csrw mtvec, t0

  # Each NAPOT entry covers sixteen bytes.
  la   s0, functions
  srli t0, s0, 2
  ori  t0, t0, 1
  .irp n,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
    csrw pmpaddr\n, t0
    csrr t1, pmpaddr\n
    bne  t1, t0, fail
    addi t0, t0, 4
  .endr
  li   t0, 0x9f9f9f9f
  .irp n,0,1,2,3
    csrw pmpcfg\n, t0
    csrr t1, pmpcfg\n
    bne  t1, t0, fail
  .endr

  li   s1, 1
  li   s2, 17
1:
  addi TESTNUM, TESTNUM, 1
  slli t0, s1, 20
  ori  t0, t0, 0x513       # addi a0, zero, region index + 1
  li   t1, 0x8067          # ret
  sw   t0, 0(s0)
  sw   t1, 4(s0)
  fence.i
  li   a0, 0
  jalr ra, 0(s0)
  bne  a0, s1, fail
  addi s0, s0, 16
  addi s1, s1, 1
  bne  s1, s2, 1b
  j    pass

  TEST_PASSFAIL

.balign 256
mtvec_handler:
  j    fail
RVTEST_CODE_END

  .data
RVTEST_DATA_BEGIN
  TEST_DATA
.balign 16
functions: .zero 256
RVTEST_DATA_END
