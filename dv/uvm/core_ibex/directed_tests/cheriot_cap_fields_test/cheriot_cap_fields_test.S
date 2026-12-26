# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# CHERIoT mode from reset: CGetHigh and CSetHigh move the metadata of a capability through an
# integer register (CSetHigh clears the tag), and CAndPerm masks the permissions of the memory root.

#include "cheriot_macros.h"

#define PERMS_MEM  0x07f
#define PERMS_SEAL 0xe01

# x14 holds the number of the failing check.
.macro check cond, rs1, rs2
  addi x14, x14, 1
  \cond \rs1, \rs2, fail
.endm

# CAndPerm of the memory root (x8) with \mask: tagged, permissions \perms.
.macro check_andperm mask, perms
  li x7, \mask
  candperm x9, x8, x7
  cgettag x6, x9
  li x7, 1
  check bne, x6, x7
  cgetperm x6, x9
  li x7, \perms
  check bne, x6, x7
.endm

  .section .text.init
  .globl _start

# Traps go to the boot address (mtcc keeps mtvec's reset value); no trap is expected.
trap_handler:
  j fail

  .org 0x80
_start:
  li x14, 0
  li x5, 1
  cspecialr x8, SCR_MTDC
  cspecialr x11, SCR_MSCRATCHC

  # The null capability has no metadata
  cgethigh x6, x0
  check bne, x6, x0

  # Writing back a capability's own metadata gives the capability without its tag
  cgethigh x6, x8
  csethigh x9, x8, x6
  ccleartag x10, x8
  csetequalexact x7, x9, x10
  check bne, x7, x5

  # The metadata of the sealing root on the address of the memory root: the sealing root's
  # permissions at that address, untagged
  li x13, 0x80000400
  csetaddr x12, x8, x13
  cgethigh x6, x11
  csethigh x9, x12, x6
  cgetaddr x7, x9
  check bne, x7, x13
  cgetperm x7, x9
  li x6, PERMS_SEAL
  check bne, x7, x6
  cgettag x7, x9
  check bne, x7, x0

  # CAndPerm keeps the permissions in the mask and the tag
  check_andperm -1, PERMS_MEM
  check_andperm (PERMS_MEM & ~1), (PERMS_MEM & ~1)
  check_andperm 0, 0

pass:
  cheriot_test_end TEST_PASS
fail:
  cheriot_test_end TEST_FAIL
