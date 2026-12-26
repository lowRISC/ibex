# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# CHERIoT mode from reset, as in CHERIoT-Sail:
# - CGetTop returns the decoded top, saturated to 0xffffffff, whatever the tag and the address;
# - CSetEqualExact detects a difference in each field: permissions, address, tag and bounds;
# - CTestSubset rd, cs1, cs2 is 1 when cs2 is a subset of cs1: equal tags, bounds inside and
#   permissions a subset.

#include "cheriot_macros.h"

# x14 holds the number of the failing check.
.macro check cond, rs1, rs2
  addi x14, x14, 1
  \cond \rs1, \rs2, fail
.endm

  .section .text.init
  .globl _start

# Traps go to the boot address (mtcc keeps mtvec's reset value); no trap is expected.
trap_handler:
  j fail

  .org 0x80
_start:
  li x14, 0
  li x13, 1

  # CGetTop
  cspecialr x8, SCR_MTDC
  cgettop x6, x8
  li x7, 0xffffffff
  check bne, x6, x7
  li x10, 512
  csetbounds x9, x8, x10
  cgettop x6, x9
  check bne, x6, x10
  li x10, 1024
  csetbounds x9, x8, x10
  cgettop x6, x9
  check bne, x6, x10
  li x10, 0x80001000
  csetaddr x9, x8, x10
  li x10, 0x100
  csetbounds x9, x9, x10
  cgettop x6, x9
  li x7, 0x80001100
  check bne, x6, x7
  cincaddrimm x9, x9, 0xf0
  cgettop x6, x9
  check bne, x6, x7
  ccleartag x9, x9
  cgettop x6, x9
  check bne, x6, x7
  # A length of 513 is rounded up to 514
  li x10, 0x80001000
  csetaddr x9, x8, x10
  li x10, 513
  csetbounds x9, x9, x10
  cgettop x6, x9
  li x7, 0x80001202
  check bne, x6, x7

  # CSetEqualExact
  cspecialr x8, SCR_MTCC
  cmove x9, x8
  csetequalexact x6, x8, x9
  check bne, x6, x13
  csetequalexact x6, x8, x8
  check bne, x6, x13
  cspecialr x10, SCR_MTDC
  csetequalexact x6, x8, x10
  check bne, x6, x0
  li x7, 0xff
  candperm x9, x8, x7
  csetequalexact x6, x8, x9
  check bne, x6, x0
  cincaddrimm x9, x8, 4
  csetequalexact x6, x8, x9
  check bne, x6, x0
  ccleartag x9, x8
  csetequalexact x6, x8, x9
  check bne, x6, x0
  li x7, 256
  csetbounds x10, x10, x7
  cspecialr x11, SCR_MTDC
  li x7, 512
  csetbounds x11, x11, x7
  csetequalexact x6, x10, x11
  check bne, x6, x0
  # Keeping every permission leaves the capability unchanged
  li x7, 0xfff
  candperm x9, x8, x7
  csetequalexact x6, x8, x9
  check bne, x6, x13

  # CTestSubset
  cspecialr x8, SCR_MTDC
  li x7, 256
  csetbounds x8, x8, x7
  cspecialr x9, SCR_MTDC
  ctestsubset x6, x9, x8
  check bne, x6, x13
  ctestsubset x6, x8, x9
  check bne, x6, x0
  ctestsubset x6, x8, x8
  check bne, x6, x13
  cspecialr x10, SCR_MTCC
  li x7, 0xff
  candperm x11, x10, x7
  ctestsubset x6, x10, x11
  check bne, x6, x13
  ctestsubset x6, x11, x10
  check bne, x6, x0
  # [0, 0x100) is not inside [0x100, 0x200): only its base is below; [0x80, 0x100) is inside
  cspecialr x12, SCR_MTDC
  li x7, 0x100
  csetaddr x12, x12, x7
  csetbounds x12, x12, x7
  ctestsubset x6, x12, x8
  check bne, x6, x0
  cspecialr x12, SCR_MTDC
  li x7, 0x80
  csetaddr x12, x12, x7
  csetbounds x12, x12, x7
  ctestsubset x6, x8, x12
  check bne, x6, x13
  # Tags must be equal, also when both are clear
  ccleartag x12, x8
  ctestsubset x6, x9, x12
  check bne, x6, x0
  ccleartag x11, x9
  ctestsubset x6, x11, x12
  check bne, x6, x13

pass:
  cheriot_test_end TEST_PASS
fail:
  cheriot_test_end TEST_FAIL
