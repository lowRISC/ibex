# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# CHERIoT mode from reset, interrupts raised with +irq_on_write. Part 1: a branch or jump to itself
# at the base of a PCC just large enough for it (c.beqz and c.jal: 2 bytes, beq: 4) is entered by
# mret with MIE = 1 and only an interrupt ends it. MEPCC must be the loop's PCC at the loop, and
# the c.jal link a tagged backward sentry to pc + 2. Part 2: a call through an interrupt-disabling
# sentry holds a pending interrupt until the return re-enables it, and a call through an enabling
# sentry takes one at once; the return through the disabling backward sentry clears MIE again.

#include "cheriot_macros.h"

#define IRQ_ADDR 0x80200040
#define MIP_MSIP 0x008
#define MIP_MTIP 0x080
#define MIP_MEIP 0x800
#define MSTATUS_MIE 0x8
#define MSTATUS_MPIE 0x80
#define MSTATUS_MPP 0x1800

# x14 holds the number of the failing check.
.macro check cond, rs1, rs2
  addi x14, x14, 1
  \cond \rs1, \rs2, fail
.endm

.macro la_hi rd, label
  lui \rd, %hi(\label)
  addi \rd, \rd, %lo(\label)
.endm

# cd = the executable root with its address at label (cd is not x7)
.macro exec_cap cd, label
  cspecialr \cd, SCR_MTCC
  la_hi x7, \label
  csetaddr \cd, \cd, x7
.endm

# Seals cd with otype
.macro seal_cap cd, otype
  cspecialr x7, SCR_MSCRATCHC
  li x6, \otype
  csetaddr x7, x7, x6
  cseal \cd, \cd, x7
.endm

# Asks the bench to drive the interrupt lines in mip, then waits until mip shows them.
.macro set_lines mip
  li x6, \mip
  sw x6, 0(x3)
1:
  csrr x7, mip
  li x6, MIP_MSIP | MIP_MTIP | MIP_MEIP
  and x7, x7, x6
  li x6, \mip
  bne x7, x6, 1b
.endm

# x5 = the trap count before; the handler must have run once, for interrupt id.
.macro check_irq id
  addi x6, x5, 1
  check bne, x10, x6
  li x6, 0x80000000 | \id
  check bne, x11, x6
  check bne, x12, x0
  cgettag x7, x13
  li x6, 1
  check bne, x7, x6
.endm

# Runs the loop at label, len bytes of PCC, until the interrupt in mip ends it.
.macro irq_loop label, len, mip, id
  la_hi x8, \label\()_done
  la_hi x9, \label
  exec_cap x12, \label
  li x6, \len
  csetboundsexact x12, x12, x6
  cspecialw SCR_MEPCC, x12
  # mret clears MPP to U each time: set it back to M
  li x6, MSTATUS_MPP | MSTATUS_MPIE
  csrs mstatus, x6
  li x15, 0
  mv x5, x10
  # The line rises irq_on_write_delay (1000) cycles after this write, while the loop runs.
  li x6, \mip
  sw x6, 0(x3)
  mret
\label\()_done:
  check_irq \id
  cgetaddr x7, x13
  check bne, x7, x9
  cgetbase x7, x13
  check bne, x7, x9
  cgetlen x7, x13
  li x6, \len
  check bne, x7, x6
  # The handler entered from M mode with MIE = 0 and MPIE = 1
  li x6, MSTATUS_MPP | MSTATUS_MIE | MSTATUS_MPIE
  and x7, x4, x6
  li x6, MSTATUS_MPP | MSTATUS_MPIE
  check bne, x7, x6
  set_lines 0
.endm

  .section .text.init
  .globl _start
  .option norvc

# Traps go to the boot address (MTCC keeps its reset value). Keeps the trap count in x10, mcause,
# mtval, MEPCC and mstatus in x11, x12, x13 and x4, and resumes at x8 in M mode with MIE = 0.
trap_handler:
  csrr x11, mcause
  csrr x12, mtval
  cspecialr x13, SCR_MEPCC
  csrr x4, mstatus
  addi x10, x10, 1
  cspecialr x7, SCR_MTCC
  csetaddr x7, x7, x8
  cspecialw SCR_MEPCC, x7
  li x7, MSTATUS_MPIE
  csrc mstatus, x7
  li x7, MSTATUS_MPP
  csrs mstatus, x7
  mret

  .org 0x80
_start:
  li x14, 0
  li x10, 0
  la_hi x8, fail
  cspecialr x3, SCR_MTDC
  li x7, IRQ_ADDR
  csetaddr x3, x3, x7
  li x7, MIP_MSIP | MIP_MTIP | MIP_MEIP
  csrs mie, x7
  # Interrupts are ignored until mnstatus.NMIE (reset 0) is set
  li x7, 0x8
  csrs 0x744, x7

  # Part 1. CJAL to itself writes the link on every pass: otype 5 (MIE = 1), address pc + 2.
  irq_loop loop_beqz, 2, MIP_MTIP, 7
  irq_loop loop_jal, 2, MIP_MSIP, 3
  cgettag x7, x1
  li x6, 1
  check bne, x7, x6
  cgettype x7, x1
  li x6, 5
  check bne, x7, x6
  cgetaddr x7, x1
  addi x6, x9, 2
  check bne, x7, x6
  irq_loop loop_beq, 4, MIP_MEIP, 11

  # Part 2a. A call through an interrupt-disabling sentry (otype 2) from MIE = 1: the timer line
  # rises in the callee and stays pending until the return, through the enabling backward sentry
  # in cra, sets MIE again. The interrupt is taken at the return address.
  li x7, MSTATUS_MIE
  csrs mstatus, x7
  exec_cap x2, callee_id
  seal_cap x2, 2
  la_hi x8, irq_id_done
  mv x5, x10
  jalr x1, 0(x2)
ret_id:
  j fail
irq_id_done:
  check_irq 7
  cgetaddr x7, x13
  la_hi x6, ret_id
  check bne, x7, x6
  set_lines 0

  # Part 2b. A call through an interrupt-enabling sentry (otype 3) from MIE = 0, with a software
  # interrupt pending: it is taken at the callee's entry. cra holds the disabling backward
  # sentry (otype 4); returning through it with MIE = 1 must clear MIE.
  li x7, MSTATUS_MIE
  csrc mstatus, x7
  set_lines MIP_MSIP
  exec_cap x2, callee_ie
  seal_cap x2, 3
  la_hi x8, irq_ie_done
  mv x5, x10
  jalr x1, 0(x2)
ret_ie:
  csrr x7, mstatus
  andi x7, x7, MSTATUS_MIE
  check bne, x7, x0
  j pass
irq_ie_done:
  check_irq 3
  cgetaddr x7, x13
  la_hi x6, callee_ie
  check bne, x7, x6
  cgettype x7, x1
  li x6, 4
  check bne, x7, x6
  cgetaddr x7, x1
  la_hi x6, ret_ie
  check bne, x7, x6
  set_lines 0
  li x7, MSTATUS_MIE
  csrs mstatus, x7
  jalr x0, 0(x1)
  j fail

pass:
  cheriot_test_end TEST_PASS
fail:
  cheriot_test_end TEST_FAIL

# Runs with MIE = 0 and the enabling backward sentry in cra; returns with the timer line pending.
callee_id:
  csrr x7, mstatus
  andi x7, x7, MSTATUS_MIE
  bnez x7, fail
  cgettype x7, x1
  li x6, 5
  bne x7, x6, fail
  set_lines MIP_MTIP
  bne x10, x5, fail
  jalr x0, 0(x1)

# The interrupt must be taken before this runs.
callee_ie:
  j fail

# Each loop starts its own PCC: c.beqz with x15 = 0, c.jal (CJAL cra) and beq.
  .balign 4
  .option push
  .option rvc
loop_beqz:
  c.beqz x15, loop_beqz
  .balign 4
loop_jal:
  c.jal loop_jal
  .option pop
  .balign 4
loop_beq:
  beq x0, x0, loop_beq
