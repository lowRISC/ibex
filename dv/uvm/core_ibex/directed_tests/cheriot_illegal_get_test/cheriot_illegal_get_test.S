# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# CHERIoT mode from reset: the single-source CHERIoT instructions (funct7 0x7f) are defined for
# rs2 = 0-4, 8-11, 15, 23 and 24, as in CHERIoT-Sail. Every other rs2 value, CGetOffset (6)
# among them, must raise an illegal-instruction exception and leave rd unwritten. In CHERIoT
# mode mtval is 0 for illegal instructions.

#include "cheriot_macros.h"

#define MCAUSE_ILLEGAL 2
#define SENTINEL 0x5a5a5a5a

  .section .text.init
  .globl _start

# Traps go to the boot address (mtcc keeps mtvec's reset value). Each trap must be an illegal
# instruction at the PC in x9; x10 counts traps and x11 keeps mtval. Returns past it.
trap_handler:
  csrr x12, mcause
  li x13, MCAUSE_ILLEGAL
  bne x12, x13, fail
  csrr x11, mtval
  addi x10, x10, 1
  cspecialr x12, SCR_MEPCC
  cgetaddr x13, x12
  bne x13, x9, fail
  cincaddrimm x12, x12, 4
  cspecialw SCR_MEPCC, x12
  mret

# x14 holds the number of the failing case.
.macro check_illegal rs2
  addi x14, x14, 1
  li x6, SENTINEL
  li x11, SENTINEL
  # Not la: AUIPC is AUIPCC in CHERIoT mode
  lui x9, %hi(1f)
  addi x9, x9, %lo(1f)
  addi x5, x10, 1
1:
  .insn r 0x5b, 0, 0x7f, x6, x8, x\rs2
  bne x10, x5, fail
  bnez x11, fail
  li x7, SENTINEL
  bne x6, x7, fail
.endm

  .org 0x80
_start:
  li x14, 0
  li x10, 0
  cspecialr x8, SCR_MTDC

  .irp rs2, 5, 6, 7, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 28, 29, 30, 31
  check_illegal \rs2
  .endr

  li x7, 20
  bne x10, x7, fail

pass:
  cheriot_test_end TEST_PASS
fail:
  cheriot_test_end TEST_FAIL
