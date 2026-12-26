# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# CHERIoT mode from reset: system-register accesses from a PCC without the SR permission, against
# CHERIoT-Sail. A CSR access (ext_check_CSR) or MRET (ext_check_xret_priv) faults with mtval
# 0x418, a CSpecialRW of a valid SCR with ((0x20 | scr) << 5) | 0x18, and nothing is written.
# An access that is illegal anyway (unknown SCR or CSR, write to a read-only CSR) is an illegal
# instruction first. The counter CSRs, which Sail lets code without SR read, are not checked.

#include "cheriot_macros.h"

#define MCAUSE_ILLEGAL 2
#define MCAUSE_CHERI 28
#define MTVAL_PCC_SR 0x418
#define SR_MTVAL(scr) (((0x20|(scr))<<5)|0x18)
#define SENTINEL 0x5a5a5a5a

.macro cspecialrw cd, scr, cs1; .insn r 0x5b, 0, 0x01, \cd, \cs1, x\scr; .endm

  .section .text.init
  .globl _start
  # The handler resumes 4 bytes past the trap, so nothing here is compressed.
  .option norvc

# Traps go to the boot address (mtcc keeps mtvec's reset value). Each trap must have a tagged
# MEPCC at the PC in x9; x10 counts traps, x11 and x12 keep mcause and mtval, x3 MEPCC's
# permissions. Returns past it, with the PCC that trapped.
trap_handler:
  csrr x11, mcause
  csrr x12, mtval
  cspecialr x13, SCR_MEPCC
  cgettag x4, x13
  beqz x4, fail
  cgetaddr x4, x13
  bne x4, x9, fail
  cgetperm x3, x13
  addi x10, x10, 1
  cincaddrimm x13, x13, 4
  cspecialw SCR_MEPCC, x13
  mret

# x14 holds the number of the failing check.
.macro check cond, rs1, rs2
  addi x14, x14, 1
  \cond \rs1, \rs2, fail
.endm

# Runs insn with PCC = cap at it, then jumps back to code with SR through x8. Expects one trap
# with mcause and mtval at insn (mcause 0: no trap).
.macro probe cap, mcause, mtval, insn:vararg
  lui x9, %hi(1f)
  addi x9, x9, %lo(1f)
  csetaddr x13, \cap, x9
  lui x7, %hi(2f)
  addi x7, x7, %lo(2f)
  csetaddr x8, x1, x7
  mv x5, x10
  jalr x0, 0(x13)
1:
  \insn
  jalr x0, 0(x8)
2:
  .if \mcause
  addi x5, x5, 1
  check bne, x10, x5
  li x7, \mcause
  check bne, x11, x7
  li x7, \mtval
  check bne, x12, x7
  .else
  check bne, x10, x5
  .endif
.endm

  .org 0x80
_start:
  li x14, 0
  li x10, 0

  # x1 = the executable root (with SR), x2 = the same without SR, still executable
  cspecialr x1, SCR_MTCC
  cgetperm x6, x1
  andi x7, x6, 0x80
  check beq, x7, x0
  li x7, ~0x80
  candperm x2, x1, x7
  cgetperm x15, x2
  andi x7, x15, 0x80
  check bne, x7, x0
  andi x7, x15, 0x100
  check beq, x7, x0

  # Controls: without SR, AUIPCC sees the reduced permissions and does not trap; with SR,
  # mscratch is written and read back
  probe x2, 0, 0, auipc x6, 0
  cgetperm x6, x6
  check bne, x6, x15
  li x6, SENTINEL
  probe x1, 0, 0, csrw mscratch, x6
  csrr x7, mscratch
  check bne, x7, x6

  # CSR accesses without SR: no write to rd or the CSR; MEPCC keeps the PCC without SR
  li x6, ~SENTINEL
  probe x2, MCAUSE_CHERI, MTVAL_PCC_SR, csrr x6, mstatus
  li x7, ~SENTINEL
  check bne, x6, x7
  check bne, x3, x15
  probe x2, MCAUSE_CHERI, MTVAL_PCC_SR, csrw mscratch, x6
  csrr x7, mscratch
  li x6, SENTINEL
  check bne, x7, x6
  li x6, 0x7ffffff0
  probe x2, MCAUSE_CHERI, MTVAL_PCC_SR, csrw mcycle, x6
  csrr x7, mcycle
  li x6, 0x40000000
  check bgeu, x7, x6

  # MRET without SR: MEPCC points at fail, so an MRET that returns fails
  lui x7, %hi(fail)
  addi x7, x7, %lo(fail)
  csetaddr x13, x1, x7
  cspecialw SCR_MEPCC, x13
  probe x2, MCAUSE_CHERI, MTVAL_PCC_SR, mret

  # SCR accesses without SR: cd and the SCR are not written
  li x6, SENTINEL
  probe x2, MCAUSE_CHERI, SR_MTVAL(SCR_MTDC), cspecialr x6, SCR_MTDC
  li x7, SENTINEL
  check bne, x6, x7
  probe x2, MCAUSE_CHERI, SR_MTVAL(SCR_MEPCC), cspecialr x6, SCR_MEPCC
  li x7, SENTINEL
  check bne, x6, x7
  cspecialr x15, SCR_MSCRATCHC
  probe x2, MCAUSE_CHERI, SR_MTVAL(SCR_MSCRATCHC), cspecialw SCR_MSCRATCHC, x2
  cspecialr x13, SCR_MSCRATCHC
  csetequalexact x7, x13, x15
  check beq, x7, x0
  probe x2, MCAUSE_CHERI, SR_MTVAL(SCR_MTCC), cspecialrw x6, SCR_MTCC, x2
  li x7, SENTINEL
  check bne, x6, x7
  cspecialr x13, SCR_MTCC
  csetequalexact x7, x13, x1
  check beq, x7, x0

  # Illegal anyway: an illegal instruction with mtval 0, not an SR fault, and rd unwritten. SCR 1
  # and 27 are not SCRs, 24 (DEPCC) is one only in debug mode.
  probe x2, MCAUSE_ILLEGAL, 0, cspecialr x6, 1
  probe x2, MCAUSE_ILLEGAL, 0, cspecialr x6, 24
  probe x2, MCAUSE_ILLEGAL, 0, cspecialr x6, 27
  probe x1, MCAUSE_ILLEGAL, 0, cspecialr x6, 1
  probe x2, MCAUSE_ILLEGAL, 0, csrr x6, 0x7ff
  probe x2, MCAUSE_ILLEGAL, 0, csrw mhartid, x6
  li x7, SENTINEL
  check bne, x6, x7

pass:
  cheriot_test_end TEST_PASS
fail:
  cheriot_test_end TEST_FAIL
