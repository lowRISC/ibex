# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# CHERIoT mode from reset: an integer result clears the whole capability of its destination.
# Each integer instruction writes x9 while x9 holds a tagged, bounded capability; x9 must then
# read untagged with zero metadata (CGetHigh), both forwarded to the next instruction and later
# from the register file. CMove keeps every field, and CSC then CLC keep the address and
# metadata (this bench has no tag memory, so the tag of a loaded capability is not checked).

#include "cheriot_macros.h"

#define PATTERN 0x5a3c96e1

# x14 holds the number of the failing check.
.macro check cond, rs1, rs2
  addi x14, x14, 1
  \cond \rs1, \rs2, fail
.endm

# CLC and CSC use the RV64 LD and SD encodings
.macro clc cd, mem;  .insn i 0x03, 3, \cd, \mem;  .endm
.macro csc cs2, mem; .insn s 0x23, 3, \cs2, \mem; .endm

.macro la_hi rd, label
  lui \rd, %hi(\label)
  addi \rd, \rd, %lo(\label)
.endm

# x9 must hold an integer: no tag and no metadata
.macro check_int
  cgettag x15, x9
  check bne, x15, x0
  cgethigh x15, x9
  check bne, x15, x0
.endm

# \insn writes x9, which held the capability x8: check x9 forwarded, then from the register file
.macro clears insn:vararg
  cmove x9, x8
  \insn
  check_int
  cmove x9, x8
  \insn
  nop
  nop
  nop
  check_int
.endm

  .section .text.init
  .globl _start
  .option norvc
  # No trap is expected; traps go to the boot address
  j fail

  .org 0x80
_start:
  li x14, 0
  # x8 = a 32-byte capability at buf (tagged, nonzero metadata); x13 = the memory root at buf
  cspecialr x13, SCR_MTDC
  la_hi x15, buf
  csetaddr x13, x13, x15
  li x15, 32
  csetboundsexact x8, x13, x15
  cgettag x15, x8
  li x1, 1
  check bne, x15, x1
  cgethigh x15, x8
  check beq, x15, x0
  li x1, PATTERN
  sw x1, 8(x13)
  csc x8, 0(x13)
  li x10, 3
  li x11, 7

  # Integer instructions of each kind
  clears addi x9, x9, 4
  clears add x9, x9, x10
  clears sub x9, x10, x9
  clears and x9, x9, x11
  clears or x9, x9, x10
  clears xor x9, x9, x11
  clears slli x9, x9, 1
  clears srl x9, x9, x10
  clears sra x9, x9, x10
  clears slt x9, x9, x10
  clears sltu x9, x10, x9
  clears lui x9, 0x12345
  clears mul x9, x9, x10
  clears divu x9, x9, x11
  clears remu x9, x9, x11
  clears csrr x9, mstatus
  clears cgetaddr x9, x8
  clears cgetlen x9, x8
  # Integer loads, also of a word that holds a capability's address
  clears lw x9, 8(x13)
  clears lw x9, 0(x13)
  clears lh x9, 4(x13)
  clears lbu x9, 0(x13)

  # CMove keeps every field
  cmove x9, x8
  csetequalexact x15, x9, x8
  li x1, 1
  check bne, x15, x1
  cgettag x15, x9
  check bne, x15, x1
  # CSC then CLC keep the address and metadata
  clc x9, 0(x13)
  cgetaddr x15, x9
  cgetaddr x1, x8
  check bne, x15, x1
  cgethigh x15, x9
  cgethigh x1, x8
  check bne, x15, x1

  cheriot_test_end TEST_PASS
fail:
  cheriot_test_end TEST_FAIL

  .data
  .balign 8
buf:
  .fill 32, 1, 0
