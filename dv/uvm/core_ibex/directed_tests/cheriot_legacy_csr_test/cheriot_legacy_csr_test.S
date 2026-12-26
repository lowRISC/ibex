# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# CHERIoT mode from reset: MTCC and MEPCC replace mtvec and mepc. As the CHERIoT ISA specifies,
# every Zicsr access to mtvec (0x305) or mepc (0x341), read or write, register or immediate form,
# is an illegal instruction, leaves rd unwritten and changes nothing.

#include "cheriot_macros.h"

#define MCAUSE_ILLEGAL 2
#define SENTINEL 0x5a5a5a5a

  .section .text.init
  .globl _start
  # The handler resumes 4 bytes past the trap, so nothing here is compressed.
  .option norvc

# Traps go to the boot address (mtcc keeps mtvec's reset value). Each trap must be an illegal
# instruction with mtval 0 at the PC in x9; x10 counts traps. Returns past it.
trap_handler:
  csrr x12, mcause
  li x13, MCAUSE_ILLEGAL
  bne x12, x13, fail
  csrr x12, mtval
  bnez x12, fail
  cspecialr x12, SCR_MEPCC
  cgetaddr x13, x12
  bne x13, x9, fail
  addi x10, x10, 1
  cincaddrimm x12, x12, 4
  cspecialw SCR_MEPCC, x12
  mret

# x14 holds the number of the failing case. The access must trap and leave x6 unwritten.
.macro expect_illegal insn:vararg
  addi x14, x14, 1
  li x6, SENTINEL
  lui x9, %hi(1f)
  addi x9, x9, %lo(1f)
  addi x5, x10, 1
1:
  \insn
  bne x10, x5, fail
  li x7, SENTINEL
  bne x6, x7, fail
.endm

  .org 0x80
_start:
  li x14, 0
  li x10, 0
  cspecialr x8, SCR_MTCC
  li x11, 0x80000100

  .irp csr, 0x305, 0x341
  expect_illegal csrr x6, \csr
  expect_illegal csrrw x6, \csr, x11
  expect_illegal csrrs x6, \csr, x11
  expect_illegal csrrc x6, \csr, x11
  expect_illegal csrrwi x6, \csr, 4
  expect_illegal csrrsi x6, \csr, 4
  expect_illegal csrrci x6, \csr, 4
  expect_illegal csrw \csr, x11
  .endr

  # MTCC is unchanged
  addi x14, x14, 1
  cspecialr x12, SCR_MTCC
  csetequalexact x6, x12, x8
  li x7, 1
  bne x6, x7, fail

pass:
  cheriot_test_end TEST_PASS
fail:
  cheriot_test_end TEST_FAIL
