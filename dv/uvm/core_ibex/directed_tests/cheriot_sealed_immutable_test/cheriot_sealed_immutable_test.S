# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# CHERIoT mode from reset: a sealed capability cannot change. As in CHERIoT-Sail, every instruction
# that derives a new address or new bounds clears the tag of a sealed source, and AUICGP clears it
# when c3 is sealed; the same instruction on the unsealed source keeps it. CAndPerm keeps a sealed
# source only when the mask keeps every architectural permission except GL.

#include "cheriot_macros.h"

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

# The instruction on the sealed x12 (tag 0) and on the unsealed x8 (tag 1). x10 holds 8.
.macro check_mod op
  \op x11, x12
  check_tag x11, 0
  \op x11, x8
  check_tag x11, 1
.endm

.macro incaddr_zero cd, cs1;  cincaddr \cd, \cs1, x0;           .endm
.macro incaddrimm_zero cd, cs1; cincaddrimm \cd, \cs1, 0;       .endm
.macro setaddr_own cd, cs1;   cgetaddr x7, \cs1; csetaddr \cd, \cs1, x7; .endm
.macro setbounds_8 cd, cs1;   csetbounds \cd, \cs1, x10;        .endm
.macro setboundsexact_8 cd, cs1; csetboundsexact \cd, \cs1, x10; .endm
.macro setboundsimm_8 cd, cs1; csetboundsimm \cd, \cs1, 8;      .endm
.macro setboundsrndn_8 cd, cs1; csetboundsrndn \cd, \cs1, x10;  .endm

# CAndPerm of the sealed x12 with mask, then its tag.
.macro check_andperm mask, tag
  li x7, \mask
  candperm x11, x12, x7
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
  li x10, 8
  cspecialr x8, SCR_MTDC   # D: data, perms 0x7f
  cspecialr x9, SCR_MTCC   # X: executable, perms 0x1eb
  # x12 = Ds9: D sealed with otype 9
  cspecialr x13, SCR_MSCRATCHC
  li x7, 9
  csetaddr x13, x13, x7
  cseal x12, x8, x13
  check_tag x12, 1

  check_mod incaddr_zero
  check_mod incaddrimm_zero
  check_mod setaddr_own
  check_mod setbounds_8
  check_mod setboundsexact_8
  check_mod setboundsimm_8
  check_mod setboundsrndn_8

  # AUICGP with c3 sealed, then unsealed
  cmove x3, x12
  auicgp x11, 0
  check_tag x11, 0
  cmove x3, x8
  auicgp x11, 0
  check_tag x11, 1

  # CAndPerm: the mask may clear GL only; bits 31:12 of the mask do not count
  check_andperm 0xfff, 1
  check_type x11, 9
  check_perm x11, 0x7f
  check_andperm 0xffe, 1
  check_type x11, 9
  check_perm x11, 0x7e
  check_andperm 0xfffffffe, 1
  check_andperm 0xffd, 0
  # The rule is on the mask: Ds9 has no U0, yet clearing it clears the tag
  check_andperm 0x7ff, 0
  # On a sentry too
  li x7, 1
  csetaddr x13, x13, x7
  cseal x12, x9, x13
  check_andperm 0xffe, 1
  check_type x11, 1
  check_perm x11, 0x1ea

pass:
  cheriot_test_end TEST_PASS
fail:
  cheriot_test_end TEST_FAIL
