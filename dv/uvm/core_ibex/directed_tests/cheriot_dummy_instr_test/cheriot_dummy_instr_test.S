# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# CHERIoT mode from reset with dummy instructions at the highest rate (mask 0). Each of 32 rounds
# checks that minstret does not count them, that a held capability is not overwritten, and that
# x0 still reads as the null capability (dummy results go to a hidden x0 that only dummy
# instructions read).

#include "cheriot_macros.h"

#define CSR_CPUCTRLSTS 0x7c0
#define CPUCTRLSTS_DUMMY_INSTR_EN 0x4

# x14 holds the number of the failing check.
.macro check cond, rs1, rs2
  addi x14, x14, 1
  \cond \rs1, \rs2, fail
.endm

  .section .text.init
  .globl _start
  .option norvc

# Traps go to the boot address; none is expected.
trap_handler:
  j fail

  .org 0x80
_start:
  li x14, 0
  # x9 = a 16-byte capability at buf from the memory root, x12 = a copy kept to the end
  cspecialr x11, SCR_MTDC
  lui x7, %hi(buf)
  addi x7, x7, %lo(buf)
  csetaddr x9, x11, x7
  csetboundsimm x9, x9, 16
  cmove x12, x9
  cgetaddr x11, x9
  li x15, 1

  csrsi CSR_CPUCTRLSTS, CPUCTRLSTS_DUMMY_INSTR_EN
  li x13, 32
round:
  # A csrr and eight nops retire between the two reads
  csrr x5, minstret
  .rept 8
  nop
  .endr
  csrr x6, minstret
  sub x7, x6, x5
  li x8, 9
  check bne, x7, x8
  # Capability work while dummy instructions are inserted
  cincaddrimm x10, x9, 4
  cgetaddr x7, x10
  sub x7, x7, x11
  li x6, 4
  check bne, x7, x6
  cgettag x7, x10
  check bne, x7, x15
  # The copy taken before dummy instructions were on is unchanged
  csetequalexact x7, x9, x12
  check bne, x7, x15
  # x0 is the null capability
  cgettag x7, x0
  check bne, x7, zero
  cgethigh x7, x0
  check bne, x7, zero
  cgetaddr x7, x0
  check bne, x7, zero
  addi x13, x13, -1
  bnez x13, round

  csrci CSR_CPUCTRLSTS, CPUCTRLSTS_DUMMY_INSTR_EN
  csrr x7, CSR_CPUCTRLSTS
  andi x7, x7, CPUCTRLSTS_DUMMY_INSTR_EN
  check bne, x7, zero

pass:
  cheriot_test_end TEST_PASS
fail:
  cheriot_test_end TEST_FAIL

  .section .data
  .balign 16
buf:
  .zero 16
