# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# CHERIoT mode from reset: CSetAddr, CIncAddr and CIncAddrImm move the cursor to every byte within
# 10 of both edges of the representable window [base, base + 2^(9+E)). As in CHERIoT-Sail, the
# address is always the requested one and the tag stays only inside the window. Each base is not
# aligned to the window, so the window crosses an aligned boundary.

#include "cheriot_macros.h"

# x14 holds the number of the failing check.
.macro check cond, rs1, rs2
  addi x14, x14, 1
  \cond \rs1, \rs2, fail
.endm

# Tag and address of the result in x11.
.macro check_res tag, addr
  cgettag x6, x11
  li x7, \tag
  check bne, x6, x7
  cgetaddr x6, x11
  li x7, \addr
  check bne, x6, x7
.endm

# The three instructions to distance d from edge e (0: base, 1: base + win). CIncAddr and
# CIncAddrImm start 16 bytes inside that edge (x9 or x10).
.macro sweep_one base, win, e, d
  .if (\e == 0 && \d >= 0) || (\e == 1 && \d < 0)
  .set exp_tag, 1
  .else
  .set exp_tag, 0
  .endif
  li x12, \base + \e * \win + \d
  csetaddr x11, x8, x12
  check_res exp_tag, \base + \e * \win + \d
  .if \e
  li x12, \d + 16
  cincaddr x11, x10, x12
  .else
  li x12, \d - 16
  cincaddr x11, x9, x12
  .endif
  check_res exp_tag, \base + \e * \win + \d
  .if \e
  cincaddrimm x11, x10, \d + 16
  .else
  cincaddrimm x11, x9, \d - 16
  .endif
  check_res exp_tag, \base + \e * \win + \d
.endm

# x8 = [base, base + len) with exact bounds, the two cursor capabilities, then both edges.
.macro sweep_cap base, len, win
  cspecialr x8, SCR_MTDC
  li x7, \base
  csetaddr x8, x8, x7
  li x7, \len
  csetboundsexact x8, x8, x7
  cgettag x6, x8
  li x7, 1
  check bne, x6, x7
  li x7, \base + 16
  csetaddr x9, x8, x7
  li x7, \base + \win - 16
  csetaddr x10, x8, x7
  cgettag x6, x9
  cgettag x7, x10
  and x6, x6, x7
  li x7, 1
  check bne, x6, x7
  .irp e, 0, 1
  .irp d, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10
  sweep_one \base, \win, \e, \d
  .endr
  .endr
.endm

  .section .text.init
  .globl _start

# Traps go to the boot address (mtcc keeps mtvec's reset value); no trap is expected.
trap_handler:
  j fail

  .org 0x80
_start:
  li x14, 0

  # Base, length, window (exponents 0, 3 and 10)
  sweep_cap 0x80104010, 16,      0x200
  sweep_cap 0x80104008, 2112,    0x1000
  sweep_cap 0x80140400, 0x40000, 0x80000

pass:
  cheriot_test_end TEST_PASS
fail:
  cheriot_test_end TEST_FAIL
