# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# CHERIoT mode from reset: CSub returns cs1.address - cs2.address as an untagged integer,
# whatever the tags and bounds of its operands.

#include "cheriot_macros.h"

# x14 holds the number of the failing check.
.macro check cond, rs1, rs2
  addi x14, x14, 1
  \cond \rs1, \rs2, fail
.endm

# Checks that x6 is the untagged integer \value.
.macro check_diff value
  li x7, \value
  check bne, x6, x7
  cgettag x7, x6
  check bne, x7, x0
.endm

  .section .text.init
  .globl _start

# Traps go to the boot address (mtcc keeps mtvec's reset value); no trap is expected.
trap_handler:
  j fail

  .org 0x80
_start:
  li x14, 0
  cspecialr x8, SCR_MTDC

  # Two tagged capabilities from the memory root, at A and B
  li x10, 0x80001234
  csetaddr x9, x8, x10
  li x11, 0x80000200
  csetaddr x12, x8, x11

  csub x6, x9, x12
  check_diff 0x1034
  csub x6, x12, x9
  check_diff -0x1034
  csub x6, x9, x9
  check_diff 0

  # Integer operands, with wrap-around
  li x5, 1
  csub x6, x0, x5
  check_diff 0xffffffff
  csub x6, x10, x11
  check_diff 0x1034

  # An untagged operand
  ccleartag x13, x9
  csub x6, x13, x12
  check_diff 0x1034

  # A 16-byte capability at A, then its address moved 64 bytes past its top
  csetboundsimm x13, x9, 16
  cincaddrimm x13, x13, 80
  csub x6, x13, x9
  check_diff 80

  # The destination is also the first source
  csub x9, x9, x12
  li x7, 0x1034
  check bne, x9, x7
  cgettag x7, x9
  check bne, x7, x0

pass:
  cheriot_test_end TEST_PASS
fail:
  cheriot_test_end TEST_FAIL
