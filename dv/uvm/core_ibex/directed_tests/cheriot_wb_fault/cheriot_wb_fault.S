# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# CHERIoT mode from reset: instructions that fault in writeback trap without writing their
# destination, while the next instruction reads it.

#include "cheriot_macros.h"

#define SCR_RESERVED 27

  .section .text.init
  .globl _start

# Traps go to the boot address (mtcc keeps mtvec's reset value). x9 names the expected trap and
# x14 holds the address of the instruction that should fault.
trap_handler:
  csrr x10, mcause
  csrr x11, mtval
  cspecialr x13, SCR_MEPCC
  cgetaddr x13, x13
  bne x13, x14, fail
  # Neither the faulting instruction nor the one behind it wrote its destination
  li x12, 0x600d
  bne x6, x12, fail
  bne x7, x12, fail
  li x12, 1
  beq x9, x12, check_cjalr
  li x12, 2
  beq x9, x12, check_cspecialrw
  j fail

check_cjalr:
  # CHERIoT fault, tag violation (2) on c8
  li x12, 28
  bne x10, x12, fail
  li x12, (8 << 5) | 2
  bne x11, x12, fail
  j cspecialrw_case

check_cspecialrw:
  # A reserved SCR is an illegal instruction with mtval 0
  li x12, 2
  bne x10, x12, fail
  bne x11, x0, fail
  j pass

  .org 0x80
_start:
  li x6, 0x600d
  li x7, 0x600d
  # An integer, so c8 is untagged
  li x8, 0x1000

  li x9, 1
  lui x14, %hi(cjalr_fault)
  addi x14, x14, %lo(cjalr_fault)
cjalr_fault:
  jalr x6, 0(x8)
  cgettag x7, x6
  j fail

cspecialrw_case:
  li x9, 2
  lui x14, %hi(cspecialrw_fault)
  addi x14, x14, %lo(cspecialrw_fault)
cspecialrw_fault:
  cspecialr x6, SCR_RESERVED
  cgettag x7, x6
  j fail

pass:
  cheriot_test_end TEST_PASS
fail:
  cheriot_test_end TEST_FAIL
