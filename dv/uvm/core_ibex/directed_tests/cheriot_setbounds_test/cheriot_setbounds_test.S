# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# CHERIoT mode from reset: CSetBounds and its variants, with CHERIoT-Sail's results. The new base
# is the cursor and the new length the request, rounded as needed. The tag stays only when the
# source is tagged and unsealed and the new bounds lie within its bounds.

#include "cheriot_macros.h"

# x14 holds the number of the failing check.
.macro check cond, rs1, rs2
  addi x14, x14, 1
  \cond \rs1, \rs2, fail
.endm

# Tag, base and length of the capability in cs.
.macro check_cap cs, tag, base, len
  cgettag x6, \cs
  li x7, \tag
  check bne, x6, x7
  cgetbase x6, \cs
  li x7, \base
  check bne, x6, x7
  cgetlen x6, \cs
  li x7, \len
  check bne, x6, x7
.endm

# x8 = [base, base + len) from the memory root, with its cursor at addr.
.macro source base, len, addr
  cspecialr x8, SCR_MTDC
  li x7, \base
  csetaddr x8, x8, x7
  li x7, \len
  csetbounds x8, x8, x7
  li x7, \addr
  csetaddr x8, x8, x7
.endm

# CSetBounds of len on x8 into x9, and the result's tag, base and length.
.macro check_sb len, tag, base, rlen
  li x10, \len
  csetbounds x9, x8, x10
  check_cap x9, \tag, \base, \rlen
.endm

  .section .text.init
  .globl _start

# Traps go to the boot address (mtcc keeps mtvec's reset value); no trap is expected.
trap_handler:
  j fail

  .org 0x80
_start:
  li x14, 0

  # From the root with cursor 0: exact, rounded up, and the cursor kept
  cspecialr x8, SCR_MTDC
  check_sb 256,  1, 0, 256
  cgetaddr x6, x9
  check bne, x6, x0
  check_sb 1001, 1, 0, 1002

  # Up to the source's top and 2 bytes past it
  source 0x80100000, 1024, 0x80100100
  check_sb 0x300, 1, 0x80100100, 0x300
  check_sb 0x302, 0, 0x80100100, 0x302

  # Cursor above the top, still representable
  source 0x80100000, 1024, 0x80100404
  check_cap x8, 1, 0x80100000, 1024
  check_sb 1, 0, 0x80100404, 1
  check_sb 7, 0, 0x80100404, 7

  # Cursor at the top: only a zero length is within the bounds
  li x7, 0x80100400
  csetaddr x8, x8, x7
  check_sb 0, 1, 0x80100400, 0
  check_sb 2, 0, 0x80100400, 2
  check_sb 3, 0, 0x80100400, 3

  # Exponent 0: two bytes, cursor 2 past the top
  source 0x80100000, 2, 0x80100004
  check_cap x8, 1, 0x80100000, 2
  check_sb 3, 0, 0x80100004, 3
  check_sb 5, 0, 0x80100004, 5

  # Exponent 24: every cursor is representable
  source 0x80000000, 0x10000000, 0x91000000
  check_cap x8, 1, 0x80000000, 0x10000000
  check_sb 0, 0, 0x91000000, 0
  check_sb 7, 0, 0x91000000, 7

  # A sealed source gives an untagged result, even within its bounds
  source 0x80100000, 1000, 0x80100064
  cspecialr x13, SCR_MSCRATCHC
  li x7, 9
  csetaddr x13, x13, x7
  cseal x8, x8, x13
  cgettag x6, x8
  li x7, 1
  check bne, x6, x7
  check_sb 0, 0, 0x80100064, 0
  check_sb 4, 0, 0x80100064, 4

  # CSetBoundsImm: the immediate is unsigned (-1 encodes 0xfff, rounded up to 4096)
  cspecialr x8, SCR_MTDC
  csetboundsimm x9, x8, 256
  check_cap x9, 1, 0, 256
  csetboundsimm x9, x8, -1
  check_cap x9, 1, 0, 4096

  # CSetBoundsExact clears the tag when the bounds would need rounding
  li x10, 256
  csetboundsexact x9, x8, x10
  check_cap x9, 1, 0, 256
  li x10, 1001
  csetboundsexact x9, x8, x10
  cgettag x6, x9
  check bne, x6, x0

  # CSetBoundsRoundDown rounds the length down instead
  csetboundsrndn x9, x8, x10
  check_cap x9, 1, 0, 1000

pass:
  cheriot_test_end TEST_PASS
fail:
  cheriot_test_end TEST_FAIL
