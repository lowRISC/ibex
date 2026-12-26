# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# CHERIoT mode from reset: bus errors on loads, stores, CLC, CSC and fetches. A write to CTL_ADDR
# tells the bench (+err_on_write) which word answers with an error. Each access that must trap
# is checked for mcause, mtval and the faulting address in mepcc, and a faulting load must leave
# its destination unchanged. A misaligned access reports the word-aligned address of its second
# half when only that half fails; CLC and CSC report their own address for an error on either
# beat. A fetch that fails on the second half of a 32-bit instruction reports pc + 2.

#include "cheriot_macros.h"

#define CTL_ADDR 0x80200050
#define MSTATUS_MPP 0x1800
#define PATTERN 0x5a3c96e1
#define CAUSE_FETCH 1
#define CAUSE_LOAD 5
#define CAUSE_STORE 7
# WORD_E is 8-byte aligned, WORD_F is the word after it
#define WORD_E 64
#define WORD_F 68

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

# Errors on the data word at buf + \off from now on
.macro data_err off
  cgetaddr x6, x13
  addi x6, x6, \off
  sw x6, 0(x3)
  .rept 16
  nop
  .endr
.endm

# Errors on the instruction word at \label from now on
.macro fetch_err label
  la_hi x6, \label
  ori x6, x6, 1
  sw x6, 0(x3)
  .rept 16
  nop
  .endr
.endm

# No more errors
.macro no_err
  sw x0, 0(x3)
  .rept 16
  nop
  .endr
.endm

# One access that must trap with mcause \cause and mtval buf + \off
.macro must_trap cause, off, insn:vararg
  cgetaddr x7, x13
  addi x7, x7, \off
  la_hi x8, done\@
  addi x5, x5, 1
at\@:
  \insn
done\@:
  check bne, x2, x5
  li x6, \cause
  check bne, x10, x6
  check bne, x11, x7
  la_hi x6, at\@
  check bne, x12, x6
.endm

# A load that must trap and keep x15
.macro load_traps off, insn:vararg
  li x15, PATTERN
  must_trap CAUSE_LOAD, \off, \insn
  li x6, PATTERN
  check bne, x15, x6
.endm

# A CLC that must trap and keep x9
.macro clc_traps off, mem
  cmove x9, x4
  must_trap CAUSE_LOAD, \off, clc x9, \mem
  csetequalexact x6, x9, x4
  li x15, 1
  check bne, x6, x15
.endm

# A fetch from \target that must trap with mtval \mtval and mepcc \epc
.macro fetch_traps target, mtval, epc
  la_hi x7, \mtval
  la_hi x8, done\@
  addi x5, x5, 1
  j \target
done\@:
  check bne, x2, x5
  li x6, CAUSE_FETCH
  check bne, x10, x6
  check bne, x11, x7
  la_hi x6, \epc
  check bne, x12, x6
.endm

  .section .text.init
  .globl _start
  .option norvc

# Traps go to the boot address. Keeps mcause in x10, mtval in x11 and the mepcc address in x12,
# counts in x2 and resumes at the address in x8. Uses only x1.
trap_handler:
  csrr x10, mcause
  csrr x11, mtval
  cspecialr x12, SCR_MEPCC
  cgetaddr x12, x12
  addi x2, x2, 1
  li x1, MSTATUS_MPP
  csrs mstatus, x1
  cspecialr x1, SCR_MEPCC
  csetaddr x1, x1, x8
  cspecialw SCR_MEPCC, x1
  mret

  .org 0x80
_start:
  li x14, 0
  li x2, 0
  li x5, 0
  la_hi x8, fail
  # x3 = the memory root at CTL_ADDR, x13 = the memory root at buf, x4 = a capability to keep
  cspecialr x3, SCR_MTDC
  li x6, CTL_ADDR
  csetaddr x3, x3, x6
  cspecialr x13, SCR_MTDC
  la_hi x6, buf
  csetaddr x13, x13, x6
  addi x6, x6, 32
  csetaddr x4, x13, x6
  csetboundsimm x4, x4, 16

  # Errors on WORD_E: aligned, misaligned (either half) and beat 1 of CLC/CSC
  data_err WORD_E
  load_traps WORD_E, lw x15, WORD_E(x13)
  must_trap CAUSE_STORE, WORD_E, sw x6, WORD_E(x13)
  load_traps WORD_E, lw x15, WORD_E-2(x13)
  load_traps WORD_E+2, lw x15, WORD_E+2(x13)
  load_traps WORD_E, lhu x15, WORD_E(x13)
  must_trap CAUSE_STORE, WORD_E, sw x6, WORD_E-2(x13)
  must_trap CAUSE_STORE, WORD_E+2, sw x6, WORD_E+2(x13)
  clc_traps WORD_E, WORD_E(x13)
  must_trap CAUSE_STORE, WORD_E, csc x4, WORD_E(x13)

  # Errors on WORD_F: the second half of a misaligned access and beat 2 of CLC/CSC
  data_err WORD_F
  load_traps WORD_F, lw x15, WORD_E+2(x13)
  must_trap CAUSE_STORE, WORD_F, sw x6, WORD_E+2(x13)
  clc_traps WORD_E, WORD_E(x13)
  must_trap CAUSE_STORE, WORD_E, csc x4, WORD_E(x13)

  # No errors: the same accesses complete
  no_err
  lw x15, WORD_E+2(x13)
  sw x6, WORD_E+2(x13)
  csc x4, WORD_E(x13)
  clc x9, WORD_E(x13)
  check bne, x2, x5
  cgetaddr x6, x9
  cgetaddr x15, x4
  check bne, x6, x15

  # Fetch errors: an aligned instruction, and a 32-bit instruction whose second half fails
  fetch_err fetch_g1
  fetch_traps fetch_g1, fetch_g1, fetch_g1
  fetch_err fetch_g2
  fetch_traps fetch_g2_pre, fetch_g2, fetch_g2_pre+2
  no_err
  check bne, x2, x5

  cheriot_test_end TEST_PASS
fail:
  cheriot_test_end TEST_FAIL

  # Only reached by jumps, far from the code above so it is not prefetched early
  .balign 256
fetch_g1:
  nop
  j fail
  .balign 256
fetch_g2_pre:
  # c.nop, then addi x0, x0, 0 across the word boundary
  .2byte 0x0001
  .2byte 0x0013
fetch_g2:
  .2byte 0x0000
  # c.unimp: reached only if the fetch did not fault
  .2byte 0x0000

  .data
  .balign 8
buf:
  .fill 128, 1, 0
