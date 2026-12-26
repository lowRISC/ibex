# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# CHERIoT mode from reset: CSC and CLC through an authority without the load/store-capability
# permission (MC), with expected values from CHERIoT-Sail.
#  - CSC of a tagged capability faults (cause 0x15) and leaves memory unchanged.
#  - CSC of an untagged capability or of c0 stores it.
#  - The store permission is checked before MC, and MC before the bounds.
#  - CLC returns the capability untagged with its address and metadata intact.
# The bench has no tag memory, so the tags stored and loaded are not checked.

#include "cheriot_macros.h"

#define MSTATUS_MPP 0x1800
#define CAUSE_CHERI 28

  .option norelax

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

# Checks that the instruction at \at trapped once with a CHERI fault and mtval \mtval
.macro check_fault at, mtval
  check bne, x2, x3
  li x15, CAUSE_CHERI
  check bne, x5, x15
  li x15, \mtval
  check bne, x6, x15
  cgetaddr x15, x7
  la_hi x1, \at
  check bne, x15, x1
.endm

# Checks the word at \off(x10)
.macro check_word off, value
  lw x15, \off(x10)
  li x1, \value
  check bne, x15, x1
.endm

  .section .text.init
  .globl _start
  .option norvc
  # Traps before MTCC is set
  j fail

  .org 0x80
_start:
  li x14, 0
  li x2, 0
  li x3, 0
  la_hi x4, fail
  # Traps go to trap_handler
  auipc x8, 0
  la_hi x1, trap_handler
  csetaddr x1, x8, x1
  cspecialw SCR_MTCC, x1

  # x12 = the memory root at buf, the tagged capability to store
  cspecialr x12, SCR_MTDC
  la_hi x15, buf
  csetaddr x12, x12, x15
  # x10 = x12 without MC, which leaves a data-only capability: GL, SD and LD
  li x15, 0x3f
  candperm x10, x12, x15
  cgettag x15, x10
  li x1, 1
  check bne, x15, x1
  cgetperm x15, x10
  li x1, 0x25
  check bne, x15, x1

  # 1. A tagged capability through x10 faults and leaves memory unchanged
  la_hi x4, s1_done
  addi x3, x3, 1
s1_at:
  csc x12, 0(x10)
s1_done:
  check_fault s1_at, (10<<5)|0x15
  check_word 0, 0x11111111
  check_word 4, 0x22222222

  # 2. An untagged capability stores through x10
  ccleartag x11, x12
  csc x11, 0(x10)
  check bne, x2, x3
  lw x15, 0(x10)
  cgetaddr x1, x11
  check bne, x15, x1
  lw x15, 4(x10)
  cgethigh x1, x11
  check bne, x15, x1

  # 3. c0 stores zeros through x10
  csc x0, 8(x10)
  check bne, x2, x3
  check_word 8, 0
  check_word 12, 0

  # 4. CLC through x10 keeps the address and metadata of the untagged capability
  clc x9, 0(x10)
  check bne, x2, x3
  cgettag x15, x9
  check bne, x15, x0
  cgetaddr x15, x9
  cgetaddr x1, x11
  check bne, x15, x1
  cgethigh x15, x9
  cgethigh x1, x11
  check bne, x15, x1

  # 5. Without SD and MC, the store permission fault wins: x9 = LD and GL only
  li x15, 0x3b
  candperm x9, x12, x15
  cgetperm x15, x9
  li x1, 0x21
  check bne, x15, x1
  la_hi x4, s5_done
  addi x3, x3, 1
s5_at:
  csc x12, 0(x9)
s5_done:
  check_fault s5_at, (9<<5)|0x13

  # 6. Out of bounds through x9 = x10 bounded to buf..buf+8: MC is checked before the bounds,
  #    and an untagged capability gets the bounds fault
  li x15, 8
  csetboundsexact x9, x10, x15
  la_hi x4, s6a_done
  addi x3, x3, 1
s6a_at:
  csc x12, 8(x9)
s6a_done:
  check_fault s6a_at, (9<<5)|0x15
  la_hi x4, s6b_done
  addi x3, x3, 1
s6b_at:
  csc x11, 8(x9)
s6b_done:
  check_fault s6b_at, (9<<5)|0x01
  check_word 8, 0
  check_word 12, 0

  cheriot_test_end TEST_PASS
fail:
  cheriot_test_end TEST_FAIL

# Keeps mcause in x5, mtval in x6 and MEPCC in x7, counts in x2 and resumes at the address in x4
# through MTCC. Uses only x1.
  .balign 4
trap_handler:
  csrr x5, mcause
  csrr x6, mtval
  cspecialr x7, SCR_MEPCC
  addi x2, x2, 1
  li x1, MSTATUS_MPP
  csrs mstatus, x1
  cspecialr x1, SCR_MTCC
  csetaddr x1, x1, x4
  cspecialw SCR_MEPCC, x1
  mret

  .data
  .balign 16
buf:
  .word 0x11111111, 0x22222222, 0x33333333, 0x44444444
