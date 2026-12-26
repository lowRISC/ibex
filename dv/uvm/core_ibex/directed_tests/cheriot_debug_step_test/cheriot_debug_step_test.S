# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# CHERIoT mode from reset: the debug SCRs, ebreak and single step, and dret to a bad DEPCC.
# Debug mode is entered four times, counted in x13:
#   0: the bench's halt request (cause 3). DScratchC0 and DScratchC1 must keep the capabilities
#      written to them; set dcsr.ebreakm.
#   1: the ebreak at brk (cause 1, DEPCC at brk). Clear ebreakm, move DEPCC past the ebreak and
#      set dcsr.step.
#   2: the step (cause 4) after one instruction, DEPCC at step_next. Clear step and the DEPCC tag.
# The dret then fetches with an untagged PCC: a CHERI fault on PCC's tag, mtval 0x402, at
# step_next. Outside debug mode the debug SCRs (24-26) are illegal instructions.

#include "cheriot_macros.h"

#define SCR_DEPCC 24
#define SCR_DSCRATCHC0 25
#define SCR_DSCRATCHC1 26
#define CSR_DCSR 0x7b0
#define CSR_DPC 0x7b1
#define DCSR_EBREAKM 0x8000
#define DCSR_STEP 0x4
#define MSTATUS_MPP 0x1800
#define CAUSE_ILLEGAL 2
#define CAUSE_CHERI 28

# x14 holds the number of the failing check.
.macro check cond, rs1, rs2
  addi x14, x14, 1
  \cond \rs1, \rs2, fail
.endm

.macro la_hi rd, label
  lui \rd, %hi(\label)
  addi \rd, \rd, %lo(\label)
.endm

# dcsr.cause must be \cause
.macro check_dcsr_cause cause
  csrr x1, CSR_DCSR
  srli x1, x1, 6
  andi x1, x1, 7
  li x15, \cause
  check bne, x1, x15
.endm

# DEPCC must be tagged, at \label, and equal to dpc
.macro check_depcc label
  cspecialr x10, SCR_DEPCC
  cgettag x1, x10
  li x15, 1
  check bne, x1, x15
  cgetaddr x1, x10
  la_hi x15, \label
  check bne, x1, x15
  csrr x15, CSR_DPC
  check bne, x1, x15
.endm

# \insn must raise an illegal instruction exception with mtval 0 at its own address
.macro probe_illegal insn:vararg
  la_hi x4, done\@
  addi x3, x3, 1
at\@:
  \insn
done\@:
  check bne, x2, x3
  li x15, CAUSE_ILLEGAL
  check bne, x5, x15
  check bne, x6, x0
  la_hi x1, at\@
  check bne, x7, x1
.endm

  .section .text.init
  .globl _start
  .option norvc
  # Debug entry (halt address) and the debug exception address: any exception there fails
  j debug_entry
  nop
  j fail

  .org 0x80
_start:
  li x14, 0
  li x2, 0
  li x3, 0
  li x13, 0
  li x15, 0
  # Ordinary traps go to trap_handler; the bad-DEPCC fetch fault resumes at after_bad
  auipc x1, 0
  la_hi x10, trap_handler
  csetaddr x1, x1, x10
  cspecialw SCR_MTCC, x1
  la_hi x4, after_bad
  addi x3, x3, 1
  # x8 = the memory root at buf, x9 = it sealed (otype 9): the values for the debug scratch SCRs
  cspecialr x8, SCR_MTDC
  la_hi x10, buf
  csetaddr x8, x8, x10
  cspecialr x1, SCR_MSCRATCHC
  li x10, 9
  csetaddr x1, x1, x10
  cseal x9, x8, x1

  # Report INITIALIZED; the bench answers with one halt request
  cspecialr x1, SCR_MTDC
  li x10, SIGNATURE_ADDR + 4
  csetaddr x1, x1, x10
  li x10, (INITIALIZED << 8) | CORE_STATUS
  sw x10, 0(x1)
  li x10, 100000
wait_for_debug:
  bnez x13, brk
  addi x10, x10, -1
  bnez x10, wait_for_debug
  j fail

brk:
  ebreak
  # The only instruction run between the ebreak and the step
  addi x15, x15, 7
step_next:
  j fail

debug_entry:
  beqz x13, halted
  li x1, 1
  beq x13, x1, at_ebreak
  li x1, 2
  beq x13, x1, stepped
  j fail

halted:
  check_dcsr_cause 3
  cspecialw SCR_DSCRATCHC0, x8
  cspecialw SCR_DSCRATCHC1, x9
  cspecialr x10, SCR_DSCRATCHC0
  csetequalexact x1, x10, x8
  li x15, 1
  check bne, x1, x15
  cspecialr x10, SCR_DSCRATCHC1
  csetequalexact x1, x10, x9
  check bne, x1, x15
  li x15, 0
  li x1, DCSR_EBREAKM
  csrs CSR_DCSR, x1
  li x13, 1
  dret

at_ebreak:
  check_dcsr_cause 1
  check_depcc brk
  li x1, DCSR_EBREAKM
  csrc CSR_DCSR, x1
  li x1, DCSR_STEP
  csrs CSR_DCSR, x1
  cincaddrimm x10, x10, 4
  cspecialw SCR_DEPCC, x10
  li x15, 0
  li x13, 2
  dret

stepped:
  # First, as the checks below use x15
  li x1, 7
  check bne, x15, x1
  check_dcsr_cause 4
  check_depcc step_next
  li x1, DCSR_STEP
  csrc CSR_DCSR, x1
  ccleartag x10, x10
  cspecialw SCR_DEPCC, x10
  li x13, 3
  dret

after_bad:
  check bne, x2, x3
  li x15, CAUSE_CHERI
  check bne, x5, x15
  li x15, 0x402
  check bne, x6, x15
  la_hi x1, step_next
  check bne, x7, x1
  li x1, 3
  check bne, x13, x1

  # The debug SCRs are illegal outside debug mode
  probe_illegal cspecialr x1, SCR_DEPCC
  probe_illegal cspecialr x1, SCR_DSCRATCHC0
  probe_illegal cspecialr x1, SCR_DSCRATCHC1
  probe_illegal cspecialw SCR_DSCRATCHC0, x8
  check bne, x2, x3

  cheriot_test_end TEST_PASS
fail:
  cheriot_test_end TEST_FAIL

# Keeps mcause in x5, mtval in x6 and the MEPCC address in x7, counts in x2 and resumes at the
# address in x4 through MTCC, as MEPCC may be untagged. Uses only x1.
  .balign 4
trap_handler:
  csrr x5, mcause
  csrr x6, mtval
  cspecialr x7, SCR_MEPCC
  cgetaddr x7, x7
  addi x2, x2, 1
  li x1, MSTATUS_MPP
  csrs mstatus, x1
  cspecialr x1, SCR_MTCC
  csetaddr x1, x1, x4
  cspecialw SCR_MEPCC, x1
  mret

  .data
  .balign 64
buf:
  .fill 64, 1, 0
