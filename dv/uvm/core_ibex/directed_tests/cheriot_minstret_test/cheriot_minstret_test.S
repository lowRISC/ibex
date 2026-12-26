# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# CHERIoT mode from reset: minstret and instret count exactly the instructions retired. Each check
# reads the counter, runs a short sequence and reads it again; the difference is the number of
# instructions that retire in between, plus 1 for the first read. CHERI instructions count once
# each. An instruction that traps does not retire; each trap handler is two instructions
# (CSpecialW MEPCC and MRET), so a sequence with one trap counts 3. Without SR, instret (0xc02) is
# read, which the CHERIoT ISA allows; minstret is read with SR.

#include "cheriot_macros.h"

#define CSR_MINSTRET 0xb02
#define CSR_INSTRET 0xc02
#define CSR_TIME 0xc01
#define MCAUSE_ILLEGAL 2
#define MCAUSE_CHERI 28

# CLC and CSC: the RV64 load and store doubleword encodings
.macro clc cd, mem;  .insn i 0x03, 3, \cd, \mem;  .endm
.macro csc cs2, mem; .insn s 0x23, 3, \cs2, \mem; .endm

# x14 holds the number of the failing check.
.macro check cond, rs1, rs2
  addi x14, x14, 1
  \cond \rs1, \rs2, fail
.endm

# The second read (x13) minus the first (x12) must be n.
.macro delta n
  sub x7, x13, x12
  li x6, \n
  check bne, x7, x6
.endm

.macro check_mcause value
  csrr x6, mcause
  li x7, \value
  check bne, x6, x7
.endm

# cd = cap with its address at label
.macro cap_at cd, cap, label
  lui x7, %hi(\label)
  addi x7, x7, %lo(\label)
  csetaddr \cd, \cap, x7
.endm

# MTCC = the reset MTCC (x15) at label
.macro set_vec label
  cap_at x6, x15, \label
  cspecialw SCR_MTCC, x6
.endm

# Runs insn between two reads of csr; n instructions must retire.
.macro count csr, n, insn:vararg
  csrr x12, \csr
  \insn
  csrr x13, \csr
  delta \n
.endm

  .section .text.init
  .globl _start
  .option norvc

# Traps go to the boot address unless a check moves MTCC; no other trap is expected.
trap_handler:
  j fail

  .org 0x80
_start:
  li x14, 0
  # x15 = the reset MTCC, x10 = the same without SR, x11 = the memory root at buf
  cspecialr x15, SCR_MTCC
  li x7, ~0x80
  candperm x10, x15, x7
  cspecialr x11, SCR_MTDC
  cap_at x11, x11, buf

  # With SR: nothing, then one instruction of each kind
  count CSR_MINSTRET, 1
  count CSR_MINSTRET, 2, auipc x4, 0
  li x5, 0xfff
  count CSR_MINSTRET, 2, candperm x4, x11, x5
  addi x5, x11, 0x10
  count CSR_MINSTRET, 2, csetaddr x4, x11, x5
  li x5, 16
  count CSR_MINSTRET, 2, csetbounds x4, x11, x5
  count CSR_MINSTRET, 2, cspecialr x4, SCR_MTDC
  count CSR_MINSTRET, 2, clc x4, 0(x11)
  count CSR_MINSTRET, 2, csc x11, 8(x11)
  count CSR_INSTRET, 2, nop

  # A taken CJALR counts once; the skipped nop does not
  cap_at x4, x15, 1f
  csrr x12, CSR_MINSTRET
  jalr x0, 0(x4)
  nop
1:
  csrr x13, CSR_MINSTRET
  delta 2

  # Traps with SR: a CJALR through c0, a read of the unimplemented time CSR and a CLC outside
  # its authority (a fault reported in writeback) do not retire
  cap_at x9, x15, 2f
  set_vec 1f
  csrr x12, CSR_MINSTRET
  jalr x0, 0(x0)
1:
  cspecialw SCR_MEPCC, x9
  mret
2:
  csrr x13, CSR_MINSTRET
  set_vec trap_handler
  delta 3
  check_mcause MCAUSE_CHERI

  cap_at x9, x15, 2f
  set_vec 1f
  csrr x12, CSR_MINSTRET
  csrr x6, CSR_TIME
1:
  cspecialw SCR_MEPCC, x9
  mret
2:
  csrr x13, CSR_MINSTRET
  set_vec trap_handler
  delta 3
  check_mcause MCAUSE_ILLEGAL

  li x5, 8
  csetbounds x2, x11, x5
  cap_at x9, x15, 2f
  set_vec 1f
  csrr x12, CSR_MINSTRET
  clc x3, 16(x2)
1:
  cspecialw SCR_MEPCC, x9
  mret
2:
  csrr x13, CSR_MINSTRET
  set_vec trap_handler
  delta 3
  check_mcause MCAUSE_CHERI

  # Without SR: instret around a nop, then back to code with SR through x9
  cap_at x9, x15, 2f
  cap_at x4, x10, 1f
  jalr x0, 0(x4)
1:
  csrr x12, CSR_INSTRET
  nop
  csrr x13, CSR_INSTRET
  jalr x0, 0(x9)
2:
  delta 2

  # Without SR, an mscratch read faults and does not retire. The handler runs on MTCC with SR
  # and resumes without SR (x3).
  cap_at x9, x15, 3f
  cap_at x3, x10, 2f
  set_vec 1f
  cap_at x4, x10, 4f
  jalr x0, 0(x4)
4:
  csrr x12, CSR_INSTRET
  csrr x6, mscratch
1:
  cspecialw SCR_MEPCC, x3
  mret
2:
  csrr x13, CSR_INSTRET
  jalr x0, 0(x9)
3:
  set_vec trap_handler
  delta 3
  check_mcause MCAUSE_CHERI
  csrr x6, mtval
  li x7, 0x418
  check bne, x6, x7

  # A trap vector without SR: the CJALR through c0 traps into it and it jumps back (x9)
  cap_at x9, x15, 2f
  cap_at x4, x10, 1f
  csrr x12, CSR_MINSTRET
  cspecialw SCR_MTCC, x4
  jalr x0, 0(x0)
1:
  jalr x0, 0(x9)
2:
  csrr x13, CSR_MINSTRET
  cspecialw SCR_MTCC, x15
  delta 3
  check_mcause MCAUSE_CHERI

pass:
  cheriot_test_end TEST_PASS
fail:
  cheriot_test_end TEST_FAIL

  .section .data
  .balign 16
buf:
  .space 32
