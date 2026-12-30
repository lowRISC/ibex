# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# CHERIoT mode from reset: PCC bounds at instruction fetch, with expected values from CHERIoT-Sail.
# Each instruction granule must satisfy base <= pc && pc + 2 <= top, and a 32-bit instruction
# needs both of its granules in bounds. A failing fetch raises a CHERI fault against PCC (mtval
# 0x401) at the instruction's own address, with MEPCC untagged, and runs nothing. Branches, CJAL,
# CJALR and MRET do not check their target: they retire and the fetch of the target faults.
# Each section runs a small region through an exact PCC. The region instructions add distinct
# bits to x13, so x13 shows which of them ran.

#include "cheriot_macros.h"

#define MSTATUS_MPP 0x1800
#define CAUSE_CHERI 28

  .option norelax

# x14 holds the number of the failing check.
.macro check cond, rs1, rs2
  addi x14, x14, 1
  \cond \rs1, \rs2, fail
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

# 64-byte alignment; RVC on so that a 2-byte gap is padded too
.macro align64
  .option push
  .option rvc
  .balign 64
  .option pop
.endm

# x9 = an exact execute capability for [\base, \top) at \base, checked
.macro region base, top
  la_hi x15, \base
  csetaddr x9, x8, x15
  la_hi x1, \top
  sub x15, x1, x15
  csetboundsexact x9, x9, x15
  cgettag x15, x9
  li x1, 1
  check bne, x15, x1
  cgettop x15, x9
  la_hi x1, \top
  check bne, x15, x1
.endm

# Expect the next trap and resume at the label after it
.macro expect_trap resume
  li x13, 0
  la_hi x4, \resume
  addi x3, x3, 1
.endm

# One fetch bounds fault at \pc, with x13 = \marker
.macro fetch_fault pc, marker
  check bne, x2, x3
  li x15, CAUSE_CHERI
  check bne, x5, x15
  li x15, 0x401
  check bne, x6, x15
  cgetaddr x15, x7
  la_hi x1, \pc
  check bne, x15, x1
  cgettag x15, x7
  check bne, x15, x0
  li x15, \marker
  check bne, x13, x15
.endm

# CJAL/CJALR link in x10: tagged, unsealed, at \label
.macro check_link label
  cgettag x15, x10
  li x1, 1
  check bne, x15, x1
  cgettype x15, x10
  check bne, x15, x0
  cgetaddr x15, x10
  la_hi x1, \label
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
  # x8 = the executable root; traps go to trap_handler
  auipc x8, 0
  la_hi x1, trap_handler
  csetaddr x1, x8, x1
  cspecialw SCR_MTCC, x1

  # 1: sequential fetch reaches the top
  region r1, r1_top
  expect_trap s2
  jalr x0, 0(x9)
s2:
  fetch_fault r1_top, 3

  # 2: a 32-bit instruction at top - 2 (0 mod 4) is out of bounds as a whole
  region r2, r2_at+2
  expect_trap s3
  jalr x0, 0(x9)
s3:
  fetch_fault r2_at, 1

  # 3: the same at top - 2 = 2 mod 4, after a word-straddling 32-bit instruction in bounds
  region r3, r3_at+2
  expect_trap s4
  jalr x0, 0(x9)
s4:
  fetch_fault r3_at, 3

  # 4: a 16-bit instruction at top - 2 (2 mod 4) runs; the fetch at the top faults
  region r4, r4_top
  expect_trap s5
  jalr x0, 0(x9)
s5:
  fetch_fault r4_top, 7

  # 5: the same at top - 2 = 0 mod 4
  region r5, r5_top
  expect_trap s6
  jalr x0, 0(x9)
s6:
  fetch_fault r5_top, 3

  # 6: a taken branch to past the top retires; the target fetch faults
  region r6, r6_top
  expect_trap s7
  jalr x0, 0(x9)
s7:
  fetch_fault r6_far, 1

  # 7: a CJAL to below the base retires and links; the target fetch faults
  region r7, r7_top
  li x10, 0
  la_hi x12, fail
  csetaddr x12, x8, x12
  expect_trap s8
  jalr x0, 0(x9)
s8:
  fetch_fault r7_below, 1
  check_link r7_top

  # 8: CJALR to a capability whose address is its top: no bounds check at the jump
  region r8, r8_top
  cincaddrimm x9, x9, 8
  cgettag x15, x9
  li x1, 1
  check bne, x15, x1
  li x10, 0
  expect_trap s9
j8:
  jalr x10, 0(x9)
  j fail
s9:
  fetch_fault r8_top, 0
  check_link j8+4

  # 9: CJALR with a negative offset to below the base
  region r9, r9_top
  expect_trap s10
  jalr x0, -4(x9)
  j fail
s10:
  fetch_fault r9_below, 0

  # 10: MRET to an MEPCC at its top
  region r10, r10_top
  cincaddrimm x9, x9, 8
  cspecialw SCR_MEPCC, x9
  cspecialr x11, SCR_MEPCC
  cgettag x15, x11
  li x1, 1
  check bne, x15, x1
  cgetaddr x15, x11
  la_hi x1, r10_top
  check bne, x15, x1
  li x1, MSTATUS_MPP
  csrs mstatus, x1
  expect_trap s11
  mret
  j fail
s11:
  fetch_fault r10_top, 0
  check bne, x2, x3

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

# Regions, entered only through their bounded PCC. Anything that runs outside one goes to fail.
  align64
r1:
  addi x13, x13, 1
  addi x13, x13, 2
r1_top:
  addi x13, x13, 4
  j fail

  align64
r2:
  addi x13, x13, 1
r2_at:
  addi x13, x13, 2
  j fail

  align64
r3:
  c_addi x13, 1
  addi x13, x13, 2
r3_at:
  addi x13, x13, 4
  j fail

  align64
r4:
  addi x13, x13, 1
  c_addi x13, 2
  c_addi x13, 4
r4_top:
  addi x13, x13, 8
  j fail

  align64
r5:
  addi x13, x13, 1
  c_addi x13, 2
r5_top:
  c_addi x13, 4
  c_addi x13, 8
  j fail

  align64
r6:
  addi x13, x13, 1
  beq x0, x0, r6_far
r6_top:
  addi x13, x13, 2
  addi x13, x13, 4
r6_far:
  addi x13, x13, 8
  j fail

  align64
r7_below:
  addi x13, x13, 2
  # Runs only if the base is not checked: fail at once rather than loop back into r7
  jalr x0, 0(x12)
r7:
  addi x13, x13, 1
  jal x10, r7_below
r7_top:
  addi x13, x13, 8
  j fail

  align64
r8:
  addi x13, x13, 1
  addi x13, x13, 2
r8_top:
  addi x13, x13, 4
  j fail

  align64
  addi x13, x13, 4
r9_below:
  addi x13, x13, 2
r9:
  addi x13, x13, 1
  addi x13, x13, 8
r9_top:
  j fail

  align64
r10:
  addi x13, x13, 1
  addi x13, x13, 2
r10_top:
  addi x13, x13, 4
  j fail
