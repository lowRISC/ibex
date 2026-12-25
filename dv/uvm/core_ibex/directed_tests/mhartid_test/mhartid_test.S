# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
#
# mhartid reads the value on hart_id_i, and writing it raises an illegal-instruction exception
# and leaves it unchanged (Privileged Spec 2.1 and 3.1.5). EXPECTED_HART_ID is the value the
# testbench drives (+hart_id=<hex>, default 0).
#
# Failure: TEST_FAIL with the failing check's code in TESTNUM (gp):
#   1  mhartid != EXPECTED_HART_ID
#   2  csrw mhartid took no illegal-instruction exception
#   3  mhartid changed after the write
#   0x100 | code  any other trap while check `code` was in progress

#include "riscv_test.h"
#include "test_macros.h"

# riscv_test.h's reset code parks every hart whose mhartid is not 0. Keep every hart running, so
# the test also runs with a non-zero hart_id_i.
#undef RISCV_MULTICORE_DISABLE
#define RISCV_MULTICORE_DISABLE

#ifndef EXPECTED_HART_ID
#define EXPECTED_HART_ID 0
#endif

RVTEST_RV32M
RVTEST_CODE_BEGIN

  li    TESTNUM, 1
  csrr  a0, mhartid
  li    t1, EXPECTED_HART_ID
  bne   a0, t1, fail

  # The handler sets s1 when the write traps as expected.
  li    TESTNUM, 2
  li    s1, 0
  li    t2, 0x5A5A5A5A
hartid_write:
  csrw  mhartid, t2
  beqz  s1, fail

  li    TESTNUM, 3
  csrr  a0, mhartid
  bne   a0, t1, fail

  TEST_PASSFAIL

# RVTEST_CODE_BEGIN's trap_vector jumps here (t5, t6 are free).
mtvec_handler:
  li    t5, 2
  bne   TESTNUM, t5, 1f
  csrr  t5, mcause
  li    t6, CAUSE_ILLEGAL_INSTRUCTION
  bne   t5, t6, 1f
  csrr  t5, mepc
  lla   t6, hartid_write
  bne   t5, t6, 1f
  li    s1, 1
  addi  t5, t5, 4
  csrw  mepc, t5
  mret
1:
  ori   TESTNUM, TESTNUM, 0x100
  j     fail

RVTEST_CODE_END

  .data
RVTEST_DATA_BEGIN
  TEST_DATA
RVTEST_DATA_END
