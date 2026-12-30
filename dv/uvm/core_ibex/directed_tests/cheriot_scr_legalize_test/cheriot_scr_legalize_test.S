# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# CHERIoT mode from reset: writes to MTCC and MEPCC are legalised as in CHERIoT-Sail (CSpecialRW).
# The written address loses bit 0 (MEPCC) or bits [1:0] (MTCC), and the tag is cleared if any of
# those bits was set, the value is sealed (its otype is kept) or it lacks execute permission.
# An untagged MTCC must not live across anything that can trap, so each MTCC probe is a write,
# a read back and a restore with nothing in between.

#include "cheriot_macros.h"

# x14 holds the number of the failing check.
.macro check cond, rs1, rs2
  addi x14, x14, 1
  \cond \rs1, \rs2, fail
.endm

.macro check_val rs, value
  li x7, \value
  check bne, \rs, x7
.endm

# Tag, otype and address (V + off) of the capability in x11.
.macro check_read tag, type, off
  cgettag x6, x11
  check_val x6, \tag
  cgettype x6, x11
  check_val x6, \type
  cgetaddr x6, x11
  addi x7, x9, \off
  check bne, x6, x7
.endm

# x12 = MTCC as installed with its address at V + off; tagged.
.macro operand off
  addi x7, x9, \off
  csetaddr x12, x10, x7
  cgettag x6, x12
  check_val x6, 1
.endm

# x12 sealed with otype 1 (a forward sentry).
.macro seal_operand
  cseal x12, x12, x13
  cgettype x6, x12
  check_val x6, 1
.endm

# MTCC := x12, x11 := MTCC, MTCC restored from x10.
.macro probe_mtcc
  cspecialw SCR_MTCC, x12
  cspecialr x11, SCR_MTCC
  cspecialw SCR_MTCC, x10
.endm

.macro probe_mepcc
  cspecialw SCR_MEPCC, x12
  cspecialr x11, SCR_MEPCC
.endm

  .section .text.init
  .globl _start

# Traps go to the boot address (mtcc keeps mtvec's reset value); no trap is expected.
trap_handler:
  j fail

  .org 0x80
_start:
  li x14, 0
  cspecialr x10, SCR_MTCC   # as installed: tagged, address V
  cgetaddr x9, x10
  cspecialr x13, SCR_MSCRATCHC
  li x7, 1
  csetaddr x13, x13, x7

  # MTCC: aligned (control), then each misaligned address, a sealed value and a data capability
  operand 0
  probe_mtcc
  check_read 1, 0, 0
  .irp off, 1, 2, 3
  operand \off
  probe_mtcc
  check_read 0, 0, 0
  .endr
  operand 0
  seal_operand
  probe_mtcc
  check_read 0, 1, 0
  cspecialr x12, SCR_MTDC
  csetaddr x12, x12, x9
  probe_mtcc
  cgettag x6, x11
  check_val x6, 0

  # MEPCC: aligned (control), 2-byte aligned (legal), odd, sealed, a data capability
  operand 0
  probe_mepcc
  check_read 1, 0, 0
  operand 2
  probe_mepcc
  check_read 1, 0, 2
  operand 1
  probe_mepcc
  check_read 0, 0, 0
  operand 0
  seal_operand
  probe_mepcc
  check_read 0, 1, 0
  cspecialr x12, SCR_MTDC
  csetaddr x12, x12, x9
  probe_mepcc
  cgettag x6, x11
  check_val x6, 0

  # MTCC was restored after every probe
  cspecialr x11, SCR_MTCC
  check_read 1, 0, 0

pass:
  cheriot_test_end TEST_PASS
fail:
  cheriot_test_end TEST_FAIL
