# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# CHERIoT mode from reset: CSpecialRW writes to MTDC, MScratchC and MNScratchC (an Ibex extension).
# Each register keeps the written capability unchanged and does not affect the other two.

#include "cheriot_macros.h"

# CSpecialRW, read and write
.macro cspecialrw cd, scr, cs1
  .insn r 0x5b, 0, 0x01, \cd, \cs1, x\scr
.endm

# Fails unless the two capabilities are the same, tag included.
.macro check_same cs1, cs2
  csetequalexact x6, \cs1, \cs2
  beq  x6, x0, fail
.endm

.macro check_tag cs1, tag
  cgettag x6, \cs1
  li   x7, \tag
  bne  x6, x7, fail
.endm

# Compares all three registers. The second round shows that a read changes none of them.
.macro check_all mtdc, mscratchc, mnscratchc
  .rept 2
  cspecialr x11, SCR_MTDC
  check_same x11, \mtdc
  cspecialr x11, SCR_MSCRATCHC
  check_same x11, \mscratchc
  cspecialr x11, SCR_MNSCRATCHC
  check_same x11, \mnscratchc
  .endr
.endm

  .section .text.init
  .globl _start

# Traps go to the boot address (mtcc keeps mtvec's reset value); no trap is expected.
trap_handler:
  j fail

  .org 0x80
_start:
  cspecialr x8, SCR_MTDC
  cspecialr x9, SCR_MSCRATCHC
  cspecialr x15, SCR_MNSCRATCHC

  # x10: bounded data capability with an odd address, x12: sealing capability,
  # x13: another bounded data capability, x14: x10 without its tag
  li   x5, 0x12345679
  csetaddr x10, x8, x5
  csetboundsimm x10, x10, 16
  check_tag x10, 1
  li   x5, 5
  csetaddr x12, x9, x5
  check_tag x12, 1
  li   x5, 0x7edcba98
  csetaddr x13, x8, x5
  csetboundsimm x13, x13, 32
  check_tag x13, 1
  ccleartag x14, x10
  check_tag x14, 0

  # One write at a time. Every register holds each value once, and no two hold the same one.
  cspecialw SCR_MTDC, x10
  check_all x10, x9, x15
  cspecialw SCR_MSCRATCHC, x12
  check_all x10, x12, x15
  cspecialw SCR_MNSCRATCHC, x13
  check_all x10, x12, x13
  cspecialw SCR_MTDC, x14
  check_all x14, x12, x13
  cspecialw SCR_MSCRATCHC, x10
  check_all x14, x10, x13
  cspecialw SCR_MNSCRATCHC, x12
  check_all x14, x10, x12
  cspecialw SCR_MTDC, x13
  check_all x13, x10, x12
  cspecialw SCR_MSCRATCHC, x14
  check_all x13, x14, x12
  cspecialw SCR_MNSCRATCHC, x10
  check_all x13, x14, x10
  cspecialw SCR_MTDC, x12
  check_all x12, x14, x10
  cspecialw SCR_MSCRATCHC, x13
  check_all x12, x13, x10
  cspecialw SCR_MNSCRATCHC, x14
  check_all x12, x13, x14

  # The new value goes in and the old one comes out of the same instruction
  cspecialrw x11, SCR_MTDC, x10
  check_same x11, x12
  check_all x10, x13, x14
  cspecialrw x11, SCR_MSCRATCHC, x12
  check_same x11, x13
  check_all x10, x12, x14
  cspecialrw x11, SCR_MNSCRATCHC, x13
  check_same x11, x14
  check_all x10, x12, x13

  # cheriot_test_end stores through MTDC
  cspecialw SCR_MTDC, x8
  check_all x8, x12, x13
pass:
  cheriot_test_end TEST_PASS
fail:
  cspecialw SCR_MTDC, x8
  cheriot_test_end TEST_FAIL
