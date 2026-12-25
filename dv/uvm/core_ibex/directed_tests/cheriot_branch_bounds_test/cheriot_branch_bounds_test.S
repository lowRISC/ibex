# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# CHERIoT mode from reset: taken branches and jumps to targets around PCC's bounds, with expected
# values from CHERIoT-Sail. Branches and CJAL do not check their target; the fetch at the target
# does (base <= pc && pc + 2 <= top). Each case runs one BEQ, CJAL, C.BEQZ or C.J at the base S of
# an exact PCC [S, T) and targets S - 4, S - 2, T - 2, T or T + 2. The slot at T - 2 is
# c.addi x13, 1 and every other slot c.ebreak. A target in bounds (only T - 2) runs that slot, and
# the fetch at T faults; any other target faults at its own fetch with nothing run. T is 0 and
# 2 modulo 4 for each kind.
# Each fault must report mcause 28, mtval 0x401 and MEPCC untagged at the faulting fetch.

#include "cheriot_macros.h"

#define MSTATUS_MPP 0x1800
#define CAUSE_CHERI 28

  .option norelax

# x14 holds the number of the failing check.
.macro check_eq rs1, rs2
  addi x14, x14, 1
  beq \rs1, \rs2, 1f
  j fail
1:
.endm

.macro la_hi rd, label
  lui \rd, %hi(\label)
  addi \rd, \rd, %lo(\label)
.endm

.macro c_addi rd, imm
  .option push
  .option rvc
  c.addi \rd, \imm
  .option pop
.endm

.macro c_ebreak
  .option push
  .option rvc
  c.ebreak
  .option pop
.endm

# One case: a \kind of \len bytes at S, PCC [S, S + \len + 2 * \k), target S + \d
.macro bcase kind, len, k, d
  # The code, in .text, 64-byte aligned
  .pushsection .text
  .option push
  .option rvc
  .balign 64
  .option pop
  c_ebreak
  c_ebreak
s\@:
  .ifc \kind, beq
  beq x0, x0, s\@ + (\d)
  .endif
  .ifc \kind, jal
  jal x0, s\@ + (\d)
  .endif
  .ifc \kind, cbeqz
  .option push
  .option rvc
  c.beqz x12, s\@ + (\d)
  .option pop
  .endif
  .ifc \kind, cj
  .option push
  .option rvc
  c.j s\@ + (\d)
  .option pop
  .endif
  # Slot i is at S + \len + 2 * i; slot \k - 1 is at T - 2
  .set slot, 0
  .rept 12
  .if slot == \k - 1
  c_addi x13, 1
  .else
  c_ebreak
  .endif
  .set slot, slot + 1
  .endr
  .popsection

  la_hi x15, s\@
  csetaddr x9, x8, x15
  li x15, \len + 2 * \k
  csetboundsexact x9, x9, x15
  cgettag x15, x9
  li x1, 1
  check_eq x15, x1
  li x13, 0
  la_hi x4, r\@
  addi x3, x3, 1
  jalr x0, 0(x9)
  j fail
r\@:
  check_eq x2, x3
  li x15, CAUSE_CHERI
  check_eq x5, x15
  li x15, 0x401
  check_eq x6, x15
  cgettag x15, x7
  check_eq x15, x0
  cgetaddr x15, x7
  .if ((\d) >= 0) && ((\d) + 2 <= \len + 2 * \k)
  la_hi x1, s\@+\len+2*\k
  check_eq x15, x1
  li x1, 1
  .else
  la_hi x1, s\@+(\d)
  check_eq x15, x1
  li x1, 0
  .endif
  check_eq x13, x1
.endm

# Below the base, just below the top, at the top and above it
.macro bset kind, len, k
  bcase \kind, \len, \k, -4
  bcase \kind, \len, \k, -2
  bcase \kind, \len, \k, \len+2*\k-2
  bcase \kind, \len, \k, \len+2*\k
  bcase \kind, \len, \k, \len+2*\k+2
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
  li x12, 0
  la_hi x4, fail
  # x8 = the executable root; traps go to trap_handler
  auipc x8, 0
  la_hi x1, trap_handler
  csetaddr x1, x8, x1
  cspecialw SCR_MTCC, x1

  bset beq, 4, 1
  bset beq, 4, 2
  bset beq, 4, 3
  bset jal, 4, 1
  bset jal, 4, 2
  bset jal, 4, 3
  bset cbeqz, 2, 1
  bset cbeqz, 2, 2
  bset cbeqz, 2, 3
  bset cj, 2, 1
  bset cj, 2, 2
  bset cj, 2, 3
  check_eq x2, x3

  cheriot_test_end TEST_PASS
fail:
  cheriot_test_end TEST_FAIL

# Keeps mcause in x5, mtval in x6 and MEPCC in x7, counts in x2 and resumes at the address in x4
# through MTCC, as MEPCC is untagged. Uses only x1.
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
