# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# Capability stores and loads while the data side sends spurious responses. Each loop stores a
# different capability with CSC, loads it back with CLC and checks its address, base and length.
# The bench memory keeps no tags, so the loaded capability is untagged.

#include "cheriot_macros.h"

#define LOOPS 128

  .option norvc
  .section .text.init
  .globl _start

# Traps go to the boot address (mtcc keeps mtvec's reset value); no trap is expected.
trap_handler:
  j fail

# CLC and CSC use the RV64 LD and SD encodings.
.macro clc cd, imm, cs1
  .insn i 0x03, 3, \cd, \imm(\cs1)
.endm
.macro csc cs2, imm, cs1
  .insn s 0x23, 3, \cs2, \imm(\cs1)
.endm

  .org 0x80
_start:
  # c5: root capability (reset value of mtdc) pointing at the slots
  cspecialr x5, SCR_MTDC
  lui x8, %hi(slots)
  addi x8, x8, %lo(slots)
  csetaddr x5, x5, x8
  li x4, LOOPS

loop:
  # c6: a tagged capability bounded to 8 bytes at one of the eight words of targets
  andi x9, x4, 7
  slli x9, x9, 3
  lui x10, %hi(targets)
  addi x10, x10, %lo(targets)
  add x10, x10, x9
  csetaddr x6, x5, x10
  csetboundsimm x6, x6, 8
  # Store it to one of two slots and load it back
  andi x11, x4, 1
  slli x11, x11, 3
  add x13, x8, x11
  csetaddr x12, x5, x13
  csc x6, 0, x12
  clc x7, 0, x12
  cgetaddr x14, x7
  bne x14, x10, fail
  cgetbase x14, x7
  bne x14, x10, fail
  cgetlen x14, x7
  li x11, 8
  bne x14, x11, fail
  addi x4, x4, -1
  bnez x4, loop

pass:
  cheriot_test_end TEST_PASS
fail:
  cheriot_test_end TEST_FAIL

  .data
  .align 3
slots:
  .word 0, 0, 0, 0
targets:
  .word 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
