# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# RV32 shift amounts use five bits. Ibex raises an illegal instruction
# exception on these reserved encodings. Run each legal form first so a
# disabled extension cannot pass the test by rejecting both encodings.

#include "riscv_test.h"
#include "test_macros.h"

  .option norvc
  .option norelax

# Each word encodes an operation on a0 with result in a2. Reset a2 to
# a sentinel to catch a write even if the high bit is silently ignored.
.macro check_pair number, legal, expected
  li   TESTNUM, \number
  .word \legal
  li   t0, \expected
  bne  a2, t0, fail

  li   s1, 0
  la   s2, 1f
  li   s3, (\legal | (1 << 25))
  li   a2, -1
1:
  .word (\legal | (1 << 25))
  beqz s1, fail
  li   t0, -1
  bne  a2, t0, fail
.endm

RVTEST_RV32M
RVTEST_CODE_BEGIN
  li   s2, 0
  li   a0, 0x9234567a
  check_pair 1, 0x00151613, 0x2468acf4   # slli by 1
  check_pair 2, 0x00155613, 0x491a2b3d   # srli by 1
  check_pair 3, 0x40155613, 0xc91a2b3d   # srai by 1
  check_pair 4, 0x60355613, 0x52468acf   # rori by 3
  j    pass

mtvec_handler:
  csrr t0, mcause
  li   t1, CAUSE_ILLEGAL_INSTRUCTION
  bne  t0, t1, fail
  csrr t0, mepc
  bne  t0, s2, fail
  csrr t1, mtval
  bne  t1, s3, fail
  li   s1, 1
  addi t0, t0, 4
  csrw mepc, t0
  mret

  TEST_PASSFAIL
RVTEST_CODE_END

  .data
RVTEST_DATA_BEGIN
  TEST_DATA
RVTEST_DATA_END
