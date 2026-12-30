# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# Check the same two opcodes as cheriot_cap_basic with CHERIoT switched off.
# Each must trap exactly once and leave its destination untouched.

#include "riscv_test.h"
#include "test_macros.h"

.macro check_disabled index, encoding, dest
  li gp, \index
  li s2, \encoding
  la s3, 1f
  li \dest, 0x1234
1:
  .word \encoding
  bne s4, gp, fail
  li t0, 0x1234
  bne \dest, t0, fail
.endm

RVTEST_RV32M
RVTEST_CODE_BEGIN
  li s4, 0
  check_disabled 1, 0xfef4835b, x6  # CGetAddr x6, c9
  check_disabled 2, 0x000014fb, x9  # AUICGP c9, 1
  TEST_PASSFAIL

  .balign 4
  .global mtvec_handler
mtvec_handler:
  csrr t5, mcause
  li t6, CAUSE_ILLEGAL_INSTRUCTION
  bne t5, t6, fail
  csrr t5, mtval
  bne t5, s2, fail
  csrr t5, mepc
  bne t5, s3, fail
  addi s4, s4, 1
  addi t5, t5, 4
  csrw mepc, t5
  mret
RVTEST_CODE_END

  .data
RVTEST_DATA_BEGIN
  TEST_DATA
RVTEST_DATA_END
