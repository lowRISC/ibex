# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# CHERIoT mode from reset: interrupts taken during CHERIoT instructions. Each round asks the bench
# for a timer, software or external interrupt (+irq_on_write), then runs a burst of CSC, CLC,
# capability arithmetic and misaligned integer accesses with MIE set. A different number of nops
# before the burst moves the interrupt through it. The handler checks the cause, mtval and mstatus,
# keeps the interrupted address and returns with mret. After each round the program checks that
# every capability and value the burst made is what it would be without the interrupt. Memory
# latencies are random, so an interrupt may also come just before a burst; at least 9 of the 12
# must come inside one. This bench has no tag memory, so CLC results are checked
# by address and metadata (cgethigh) only.

#include "cheriot_macros.h"

#define IRQ_ADDR 0x80200040
#define MIP_MSIP 0x008
#define MIP_MTIP 0x080
#define MIP_MEIP 0x800
#define MSTATUS_MIE 0x8
#define MSTATUS_MPIE 0x80
#define MSTATUS_MPP 0x1800
#define PATTERN 0x5a3c96e1
#define INSIDE 120
#define PASSES 8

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

# One round: interrupt mip, pre nops before the burst
.macro round mip, pre
  cmove x9, x8
  li x7, PATTERN
  li x6, \mip
  sw x6, 0(x3)
  addi x5, x5, 1
  li x6, MSTATUS_MIE
  csrs mstatus, x6
  .rept \pre
  nop
  .endr
  # Each pass builds on the last, so a lost or repeated instruction shows in the final state.
burst_start\@:
  .rept PASSES
  cincaddrimm x9, x9, 1
  csc x9, 0(x13)
  clc x10, 0(x13)
  addi x7, x7, 3
  sw x7, 17(x13)
  lw x15, 17(x13)
  csetboundsimm x12, x9, 8
  sh x7, 25(x13)
  clc x11, 0(x13)
  .endr
burst_end\@:
  # Wait (bounded) for the handler if the interrupt has not come yet; it must not have.
  li x6, 200
1:
  beq x2, x5, 2f
  addi x6, x6, -1
  bnez x6, 1b
2:
  li x6, MSTATUS_MIE
  csrc mstatus, x6
  check bne, x2, x5
  # Count the interrupts taken inside the burst
  la_hi x6, burst_start\@
  bltu x1, x6, 3f
  la_hi x6, burst_end\@
  bgeu x1, x6, 3f
  lw x6, INSIDE(x13)
  addi x6, x6, 1
  sw x6, INSIDE(x13)
3:
  check_state
.endm

# Everything the burst made, against the values it must have
.macro check_state
  # x15 is the burst's last load of the misaligned word
  check bne, x15, x7
  # x8 is untouched; x9 = x8 + PASSES and tagged
  csetequalexact x6, x8, x4
  li x15, 1
  check bne, x6, x15
  cgetaddr x6, x9
  cgetaddr x15, x8
  addi x15, x15, PASSES
  check bne, x6, x15
  cgettag x6, x9
  li x15, 1
  check bne, x6, x15
  # x10 and x11 hold what the last CSC wrote (address and metadata; this bench keeps no tags)
  cgetaddr x6, x10
  cgetaddr x15, x9
  check bne, x6, x15
  cgethigh x6, x10
  cgethigh x15, x9
  check bne, x6, x15
  cgetaddr x6, x11
  cgetaddr x15, x9
  check bne, x6, x15
  # x12 = x9 with 8-byte bounds, tagged
  cgetbase x6, x12
  cgetaddr x15, x9
  check bne, x6, x15
  cgetlen x6, x12
  li x15, 8
  check bne, x6, x15
  cgettag x6, x12
  li x15, 1
  check bne, x6, x15
  # x7 = PATTERN + 3 * PASSES; the misaligned word and halfword hold it
  li x6, PATTERN + 3 * PASSES
  check bne, x7, x6
  lw x15, 17(x13)
  check bne, x15, x7
  lhu x6, 25(x13)
  slli x15, x7, 16
  srli x15, x15, 16
  check bne, x6, x15
.endm

  .section .text.init
  .globl _start
  .option norvc

# Traps go to the boot address. Only interrupts are expected: from M mode with MIE set, mtval 0.
# Keeps the count in x2 and the interrupted address in x1, lowers the lines and returns through
# MEPCC (an untagged one would fault on the fetch). Uses only x1.
trap_handler:
  csrr x1, mcause
  bgez x1, fail
  csrr x1, mtval
  bnez x1, fail
  csrr x1, mstatus
  andi x1, x1, MSTATUS_MIE | MSTATUS_MPIE
  addi x1, x1, -MSTATUS_MPIE
  bnez x1, fail
  addi x2, x2, 1
  sw x0, 0(x3)
1:
  csrr x1, mip
  bnez x1, 1b
  li x1, MSTATUS_MPP
  csrs mstatus, x1
  cspecialr x1, SCR_MEPCC
  cgetaddr x1, x1
  mret

  .org 0x80
_start:
  li x14, 0
  li x2, 0
  li x5, 0
  cspecialr x3, SCR_MTDC
  li x6, IRQ_ADDR
  csetaddr x3, x3, x6
  # x13 = the memory root at buf, x8 = a 64-byte capability at buf + 32, x4 = a copy of x8
  cspecialr x13, SCR_MTDC
  la_hi x6, buf
  csetaddr x13, x13, x6
  addi x6, x6, 32
  csetaddr x8, x13, x6
  csetboundsimm x8, x8, 64
  cmove x4, x8
  li x7, PATTERN
  li x6, MIP_MSIP | MIP_MTIP | MIP_MEIP
  csrs mie, x6
  # Interrupts are ignored until mnstatus.NMIE (reset 0) is set; mret must stay in M mode
  li x6, 0x8
  csrs 0x744, x6
  li x6, MSTATUS_MPP
  csrs mstatus, x6

  round MIP_MTIP, 0
  round MIP_MSIP, 2
  round MIP_MEIP, 4
  round MIP_MTIP, 6
  round MIP_MSIP, 8
  round MIP_MEIP, 10
  round MIP_MTIP, 12
  round MIP_MSIP, 14
  round MIP_MEIP, 16
  round MIP_MTIP, 18
  round MIP_MSIP, 20
  round MIP_MEIP, 22

  lw x6, INSIDE(x13)
  li x15, 9
  check bltu, x6, x15
  cheriot_test_end TEST_PASS
fail:
  cheriot_test_end TEST_FAIL

  .data
  .balign 8
buf:
  .fill 128, 1, 0
