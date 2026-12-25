# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# CHERIoT mode from reset: debug mode skips the capability checks on loads and stores. The
# program makes four bad authorities (untagged, zero length, no store permission, sealed) and
# waits for the bench's single halt request. In debug mode DEPCC must be the tagged PCC at dpc,
# and loads, stores and a CLC through the bad authorities must complete without an exception.
# After dret the program checks what the debug-mode stores wrote, then the same accesses must
# fault with the CHERI cause in mtval.

#include "cheriot_macros.h"

#define SCR_DEPCC 24
#define MSTATUS_MPP 0x1800
#define CAUSE_CHERI 28
#define PERMS_EXE 0x1eb
# Memory root without SD (CGetPerm bit 2)
#define PERMS_NO_SD 0x7b
#define DATA_A 0x1234abcd
#define DATA_B 0x5a5a0000

# x14 holds the number of the failing check.
.macro check cond, rs1, rs2
  addi x14, x14, 1
  \cond \rs1, \rs2, fail
.endm

# CLC uses the RV64 LD encoding
.macro clc cd, mem;  .insn i 0x03, 3, \cd, \mem;  .endm

.macro la_hi rd, label
  lui \rd, %hi(\label)
  addi \rd, \rd, %lo(\label)
.endm

# \insn must raise a CHERI exception with \mtval at its own address
.macro probe mtval, insn:vararg
  la_hi x4, done\@
  addi x3, x3, 1
at\@:
  \insn
done\@:
  check bne, x2, x3
  li x15, CAUSE_CHERI
  check bne, x5, x15
  li x15, \mtval
  check bne, x6, x15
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
  la_hi x4, fail
  # Ordinary traps go to trap_handler
  auipc x1, 0
  la_hi x15, trap_handler
  csetaddr x1, x1, x15
  cspecialw SCR_MTCC, x1
  # x12 = the memory root at buf; DATA_B in buf[0..3] and buf[32..39]
  cspecialr x12, SCR_MTDC
  la_hi x15, buf
  csetaddr x12, x12, x15
  li x15, DATA_B
  sw x15, 0(x12)
  sw x15, 32(x12)
  sw x15, 36(x12)
  # x8 untagged, x9 zero length, x10 without SD, x11 sealed (otype 9), all at buf
  ccleartag x8, x12
  csetbounds x9, x12, x0
  li x15, PERMS_NO_SD
  candperm x10, x12, x15
  cspecialr x1, SCR_MSCRATCHC
  li x15, 9
  csetaddr x1, x1, x15
  cseal x11, x12, x1

  # Report INITIALIZED; the bench answers with one halt request
  cspecialr x1, SCR_MTDC
  li x15, SIGNATURE_ADDR + 4
  csetaddr x1, x1, x15
  li x15, (INITIALIZED << 8) | CORE_STATUS
  sw x15, 0(x1)
  # The halt can come as soon as the store has completed
wait_start:
  li x15, 100000
wait_for_debug:
  bnez x13, resumed
  addi x15, x15, -1
  bnez x15, wait_for_debug
wait_end:
  j fail

# Debug mode: x13 counts the checks done here; any exception goes to the debug exception address
debug_entry:
  bnez x13, fail
  # DEPCC is the PCC at dpc, between wait_start and wait_end
  cspecialr x1, SCR_DEPCC
  cgettag x15, x1
  addi x13, x13, 1
  beqz x15, fail
  cgetperm x15, x1
  li x5, PERMS_EXE
  addi x13, x13, 1
  bne x15, x5, fail
  cgetaddr x15, x1
  csrr x5, dpc
  addi x13, x13, 1
  bne x15, x5, fail
  la_hi x5, wait_start
  addi x13, x13, 1
  bltu x15, x5, fail
  la_hi x5, wait_end
  addi x13, x13, 1
  bgeu x15, x5, fail
  # Accesses through each bad authority complete
  li x15, DATA_A
  sw x15, 4(x8)
  lw x5, 0(x8)
  li x15, DATA_B
  addi x13, x13, 1
  bne x5, x15, fail
  lw x5, 0(x9)
  addi x13, x13, 1
  bne x5, x15, fail
  li x15, DATA_A
  sw x15, 8(x10)
  sh x15, 12(x10)
  lw x5, 0(x11)
  li x15, DATA_B
  addi x13, x13, 1
  bne x5, x15, fail
  clc x1, 32(x8)
  cgetaddr x5, x1
  addi x13, x13, 1
  bne x5, x15, fail
  dret

resumed:
  li x15, 9
  check bne, x13, x15
  # What the debug-mode stores wrote
  li x1, DATA_A
  lw x15, 4(x12)
  check bne, x15, x1
  lw x15, 8(x12)
  check bne, x15, x1
  lhu x15, 12(x12)
  li x1, DATA_A & 0xffff
  check bne, x15, x1

  # Outside debug mode the same accesses fault: tag 0x02, bounds 0x01, SD 0x13, seal 0x03
  probe 0x102, lw x15, 0(x8)
  probe 0x102, sw x15, 4(x8)
  probe 0x121, lw x15, 0(x9)
  probe 0x153, sw x15, 8(x10)
  probe 0x153, sh x15, 12(x10)
  probe 0x163, lw x15, 0(x11)
  probe 0x102, clc x1, 32(x8)
  check bne, x2, x3

  cheriot_test_end TEST_PASS
fail:
  cheriot_test_end TEST_FAIL

# Keeps mcause in x5, mtval in x6 and the MEPCC address in x7, counts in x2 and resumes at the
# address in x4. Uses only x1.
  .balign 4
trap_handler:
  csrr x5, mcause
  csrr x6, mtval
  cspecialr x7, SCR_MEPCC
  cgetaddr x7, x7
  addi x2, x2, 1
  li x1, MSTATUS_MPP
  csrs mstatus, x1
  cspecialr x1, SCR_MEPCC
  csetaddr x1, x1, x4
  cspecialw SCR_MEPCC, x1
  mret

  .data
  .balign 64
buf:
  .fill 64, 1, 0
