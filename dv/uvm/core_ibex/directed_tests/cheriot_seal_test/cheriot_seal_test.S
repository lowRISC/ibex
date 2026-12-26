# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# CHERIoT mode from reset: CSeal and CUnseal, each arm against CHERIoT-Sail. Neither instruction
# traps; a failing arm clears the tag. CSeal needs a tagged, unsealed authority with SE, its address
# within its bounds, an unsealed source, and an otype of 1-7 for executable and 9-15 for other
# sources. CUnseal needs a tagged, unsealed authority with US whose bounds hold the source's otype;
# the result is global only if both operands are.

#include "cheriot_macros.h"

#define PERM_GL 0x1

# x14 holds the number of the failing check.
.macro check cond, rs1, rs2
  addi x14, x14, 1
  \cond \rs1, \rs2, fail
.endm

.macro check_tag cs, tag
  cgettag x6, \cs
  li x7, \tag
  check bne, x6, x7
.endm

.macro check_type cs, type
  cgettype x6, \cs
  li x7, \type
  check bne, x6, x7
.endm

.macro check_perm cs, perm
  cgetperm x6, \cs
  li x7, \perm
  check bne, x6, x7
.endm

# x10 = the sealing root with address n.
.macro sealer n
  cspecialr x10, SCR_MSCRATCHC
  li x7, \n
  csetaddr x10, x10, x7
.endm

# CSeal of cs1 with the sealing root at address n, into x11.
.macro check_seal cs1, n, tag
  sealer \n
  cseal x11, \cs1, x10
  check_tag x11, \tag
.endm

  .section .text.init
  .globl _start

# Traps go to the boot address (mtcc keeps mtvec's reset value); no trap is expected.
trap_handler:
  j fail

  .org 0x80
_start:
  li x14, 0
  cspecialr x8, SCR_MTDC   # D: data, perms 0x7f
  cspecialr x9, SCR_MTCC   # X: executable, perms 0x1eb

  # CSeal: the edges of the permitted otypes
  check_seal x8, 9, 1
  check_type x11, 9
  check_seal x8, 15, 1
  check_type x11, 15
  check_seal x9, 1, 1
  check_type x11, 1
  check_seal x9, 7, 1
  check_type x11, 7

  # CSeal: otypes outside the range of each kind (all 32 address bits count)
  .irp n, 0, 8, 9, 0x101
  check_seal x9, \n, 0
  .endr
  .irp n, 0, 1, 7, 8, 16, 0x109
  check_seal x8, \n, 0
  .endr

  # CSeal: an untagged authority
  sealer 9
  ccleartag x10, x10
  cseal x11, x8, x10
  check_tag x11, 0

  # CSeal: a sealed authority
  sealer 9
  cseal x12, x10, x10
  check_tag x12, 1
  cseal x11, x8, x12
  check_tag x11, 0

  # CSeal: an authority without SE
  sealer 9
  li x7, 0xbff
  candperm x12, x10, x7
  check_perm x12, 0xa01
  cseal x11, x8, x12
  check_tag x11, 0

  # CSeal: an authority [9, 12) with its address at 11, then at the top
  sealer 9
  csetboundsimm x12, x10, 3
  li x7, 11
  csetaddr x12, x12, x7
  cseal x11, x8, x12
  check_tag x11, 1
  li x7, 12
  csetaddr x12, x12, x7
  check_tag x12, 1
  cseal x11, x8, x12
  check_tag x11, 0

  # CSeal: a sealed source
  sealer 9
  cseal x12, x8, x10
  sealer 10
  cseal x11, x12, x10
  check_tag x11, 0

  # CUnseal: Ds9 back to D, also with an authority address other than the otype
  sealer 9
  cseal x12, x8, x10
  cunseal x11, x12, x10
  check_tag x11, 1
  check_type x11, 0
  csetequalexact x6, x11, x8
  li x7, 1
  check bne, x6, x7
  sealer 0
  cunseal x11, x12, x10
  check_tag x11, 1

  # CUnseal: an untagged authority, an unsealed source, a sealed authority, no US
  sealer 9
  ccleartag x13, x10
  cunseal x11, x12, x13
  check_tag x11, 0
  cunseal x11, x8, x10
  check_tag x11, 0
  cseal x13, x10, x10
  cunseal x11, x12, x13
  check_tag x11, 0
  li x7, 0xdff
  candperm x13, x10, x7
  check_perm x13, 0xc01
  cunseal x11, x12, x13
  check_tag x11, 0

  # CUnseal: an authority [10, 12) holds otypes 10 and 11 only
  sealer 10
  csetboundsimm x13, x10, 2
  cunseal x11, x12, x13
  check_tag x11, 0
  .irp n, 10, 11, 12
  sealer \n
  cseal x12, x8, x10
  cunseal x11, x12, x13
  .if \n == 12
  check_tag x11, 0
  .else
  check_tag x11, 1
  .endif
  .endr

  # CUnseal: the result is global only if the source and the authority are
  sealer 9
  cseal x12, x8, x10
  li x7, ~PERM_GL
  candperm x13, x10, x7
  check_perm x13, 0xe00
  cunseal x11, x12, x13
  check_tag x11, 1
  check_perm x11, 0x7e
  candperm x12, x8, x7
  cseal x12, x12, x10
  cunseal x11, x12, x10
  check_tag x11, 1
  check_perm x11, 0x7e

  # CUnseal: a sentry
  sealer 1
  cseal x12, x9, x10
  cunseal x11, x12, x10
  check_tag x11, 1
  check_perm x11, 0x1eb

pass:
  cheriot_test_end TEST_PASS
fail:
  cheriot_test_end TEST_FAIL
