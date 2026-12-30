# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# CHERIoT mode from reset: CJALR (the JALR encoding) against CHERIoT-Sail. The allowed otypes of
# cs1 depend on the register pair: a return (cd = c0, cs1 = cra) needs a backward sentry (4, 5), a
# call (cd = cra) an unsealed capability or a forward sentry (1-3), any other pair an unsealed
# capability or otype 1. The checks run in this order: tag (cause 0x02), then a sealed cs1 with a
# nonzero offset or a type not allowed (0x03), then execute permission (0x11). A fault leaves cd
# unwritten and reports cs1's index in mtval[9:5], with MEPCC at the CJALR.

#include "cheriot_macros.h"

#define MCAUSE_CHERI 28
#define CAUSE_TAG 0x02
#define CAUSE_SEAL 0x03
#define CAUSE_EXEC 0x11
#define SENTINEL 0x5a5a5a5a

  .section .text.init
  .globl _start
  # The handler resumes 4 bytes past the trap, so nothing here is compressed.
  .option norvc

# Traps go to the boot address (mtcc keeps mtvec's reset value). Each trap must have a tagged
# MEPCC at the PC in x9; x10 counts traps, x11 and x12 keep mcause and mtval. Returns past it.
trap_handler:
  csrr x11, mcause
  csrr x12, mtval
  cspecialr x13, SCR_MEPCC
  cgettag x4, x13
  beqz x4, fail
  cgetaddr x4, x13
  bne x4, x9, fail
  addi x10, x10, 1
  cincaddrimm x13, x13, 4
  cspecialw SCR_MEPCC, x13
  mret

# cd = the executable root (or the memory root) with its address at target.
.macro exec_cap cd, target
  cspecialr \cd, SCR_MTCC
  lui x7, %hi(\target)
  addi x7, x7, %lo(\target)
  csetaddr \cd, \cd, x7
.endm

.macro data_cap cd, target
  cspecialr \cd, SCR_MTDC
  lui x7, %hi(\target)
  addi x7, x7, %lo(\target)
  csetaddr \cd, \cd, x7
.endm

# Seals cd with otype; the result must be tagged.
.macro seal_cap cd, otype
  cspecialr x13, SCR_MSCRATCHC
  li x7, \otype
  csetaddr x13, x13, x7
  cseal \cd, \cd, x13
  cgettag x7, \cd
  beqz x7, fail
.endm

# x14 holds the number of the failing case. The CJALR must trap with cause against register reg;
# its targets are `wild`, so a jump instead of a trap fails too.
.macro expect_fault cause, reg, insn:vararg
  addi x14, x14, 1
  lui x9, %hi(1f)
  addi x9, x9, %lo(1f)
  addi x5, x10, 1
1:
  \insn
  bne x10, x5, fail
  li x7, MCAUSE_CHERI
  bne x11, x7, fail
  li x7, (\reg << 5) | \cause
  bne x12, x7, fail
.endm

  .org 0x80
_start:
  li x14, 0
  li x10, 0

  # The null capability and an untagged one
  expect_fault CAUSE_TAG, 0, jalr x0, 0(x0)
  exec_cap x8, wild
  ccleartag x8, x8
  expect_fault CAUSE_TAG, 8, jalr x0, 0(x8)

  # No execute permission; an untagged one fails on the tag first
  data_cap x8, wild
  expect_fault CAUSE_EXEC, 8, jalr x0, 0(x8)
  ccleartag x8, x8
  expect_fault CAUSE_TAG, 8, jalr x0, 0(x8)

  # A sealed data capability is never a sentry: seal before execute permission
  data_cap x8, wild
  seal_cap x8, 9
  expect_fault CAUSE_SEAL, 8, jalr x0, 0(x8)

  # A forward sentry with an offset, and otypes 2 and 4 through cd = c0, cs1 = c8
  exec_cap x8, wild
  seal_cap x8, 1
  expect_fault CAUSE_SEAL, 8, jalr x0, 4(x8)
  exec_cap x8, wild
  seal_cap x8, 2
  expect_fault CAUSE_SEAL, 8, jalr x0, 0(x8)
  exec_cap x8, wild
  seal_cap x8, 4
  expect_fault CAUSE_SEAL, 8, jalr x0, 0(x8)

  # A backward sentry through cd = cra: the fault leaves cra unwritten
  li x1, SENTINEL
  expect_fault CAUSE_SEAL, 8, jalr x1, 0(x8)
  li x7, SENTINEL
  bne x1, x7, fail

  # A return through cra needs a backward sentry: unsealed and otype 1 fault
  exec_cap x1, wild
  expect_fault CAUSE_SEAL, 1, jalr x0, 0(x1)
  seal_cap x1, 1
  expect_fault CAUSE_SEAL, 1, jalr x0, 0(x1)

  # Controls: otype 1 through cd = c0, then a call through a forward sentry (otype 2) and the
  # return through the backward sentry it leaves in cra, with no trap
  addi x14, x14, 1
  mv x5, x10
  exec_cap x8, 2f
  seal_cap x8, 1
  jalr x0, 0(x8)
  j fail
2:
  exec_cap x8, 3f
  seal_cap x8, 2
  jalr x1, 0(x8)
  j 4f
3:
  cgettype x7, x1
  beqz x7, fail
  jalr x0, 0(x1)
  j fail
4:
  bne x10, x5, fail

pass:
  cheriot_test_end TEST_PASS
fail:
  cheriot_test_end TEST_FAIL

# The target of every CJALR that must fault, also with an offset of 4.
wild:
  .rept 4
  j fail
  .endr
