# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# CHERIoT mode from reset: the ends of the address space, with expected values from CHERIoT-Sail.
#  - A CJAL at 0xfffffffc under the root PCC links to 0: tagged and unsealed.
#  - A 32-bit instruction at 0xfffffffe runs under the root PCC: its second granule is at 0, which
#    is in bounds as the root's top is 2^32.
#  - CLC at 0xfffffff8 is in bounds against a top of 2^32, and out of bounds against 0xfffffffc.
#  - MRET to an untagged MEPCC whose address is its top faults on the tag (mtval 0x402) rather
#    than the bounds.
# The code at the top of memory is copied there from templates in .data.

#include "cheriot_macros.h"

#define MSTATUS_MPP 0x1800
#define CAUSE_CHERI 28

  .option norelax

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

# Copy word \i of \tmpl to \dst + 4 * \i (x13 = the memory root, x12 = scratch)
.macro copy_word tmpl, dst, i
  la_hi x15, \tmpl
  csetaddr x13, x13, x15
  lw x1, (4 * \i)(x13)
  li x15, \dst
  csetaddr x12, x13, x15
  sw x1, (4 * \i)(x12)
.endm

# x11 = a PCC to come back to at \label; jump to \addr through the executable root
.macro run_at addr, label
  auipc x11, 0
  la_hi x15, \label
  csetaddr x11, x11, x15
  li x15, \addr
  csetaddr x9, x8, x15
  jalr x0, 0(x9)
  j fail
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
  # x8 = the executable root; traps go to trap_handler; x13 = the memory root
  auipc x8, 0
  la_hi x1, trap_handler
  csetaddr x1, x8, x1
  cspecialw SCR_MTCC, x1
  cspecialr x13, SCR_MTDC

  # CJAL at 0xfffffffc to 0xfffffff0, which returns through x11
  copy_word tmpl_a, 0xfffffff0, 0
  copy_word tmpl_a, 0xfffffff0, 1
  copy_word tmpl_a, 0xfffffff0, 2
  copy_word tmpl_a, 0xfffffff0, 3
  fence.i
  li x10, 0
  run_at 0xfffffffc, ret_a
ret_a:
  cgettag x15, x10
  li x1, 1
  check bne, x15, x1
  cgetaddr x15, x10
  check bne, x15, x0
  cgettype x15, x10
  check bne, x15, x0
  check bne, x2, x3

  # A 32-bit instruction across the top of memory
  copy_word tmpl_b, 0xfffffffc, 0
  copy_word tmpl_b, 0xfffffffc, 1
  copy_word tmpl_b, 0xfffffffc, 2
  fence.i
  li x10, 0
  run_at 0xfffffffc, ret_b
ret_b:
  li x15, 1
  check bne, x10, x15
  check bne, x2, x3

  # CLC at 0xfffffff8: in bounds against 2^32, not against 0xfffffffc
  cspecialr x12, SCR_MTDC
  li x15, 0xfffffff8
  csetaddr x12, x12, x15
  clc x9, 0(x12)
  check bne, x2, x3
  li x15, 0xfffffff0
  csetaddr x12, x12, x15
  li x15, 16
  csetboundsexact x10, x12, x15
  cgettag x15, x10
  li x1, 1
  check bne, x15, x1
  clc x9, 8(x10)
  check bne, x2, x3
  li x15, 12
  csetboundsexact x10, x12, x15
  la_hi x4, clc_done
  addi x3, x3, 1
clc_at:
  clc x9, 8(x10)
clc_done:
  check bne, x2, x3
  li x15, CAUSE_CHERI
  check bne, x5, x15
  li x15, (10 << 5) | 0x1
  check bne, x6, x15
  cgetaddr x15, x7
  la_hi x1, clc_at
  check bne, x15, x1

  # MRET to an untagged MEPCC at its top: the tag fault wins
  la_hi x15, r_mret
  csetaddr x9, x8, x15
  li x15, 8
  csetboundsexact x9, x9, x15
  cincaddrimm x9, x9, 8
  ccleartag x9, x9
  cspecialw SCR_MEPCC, x9
  li x1, MSTATUS_MPP
  csrs mstatus, x1
  la_hi x4, mret_done
  addi x3, x3, 1
  mret
  j fail
mret_done:
  check bne, x2, x3
  li x15, CAUSE_CHERI
  check bne, x5, x15
  li x15, 0x402
  check bne, x6, x15
  cgetaddr x15, x7
  la_hi x1, r_mret+8
  check bne, x15, x1
  cgettag x15, x7
  check bne, x15, x0

  cheriot_test_end TEST_PASS
fail:
  cheriot_test_end TEST_FAIL

# Keeps mcause in x5, mtval in x6 and MEPCC in x7, counts in x2 and resumes at the address in x4
# through MTCC, as MEPCC may be untagged. Uses only x1.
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

  .balign 64
r_mret:
  nop
  nop
  j fail

  .data
  .balign 16
# For 0xfffffff0: return through x11, two nops, and at 0xfffffffc a CJAL to 0xfffffff0
tmpl_a:
  jalr x0, 0(x11)
  nop
  nop
  jal x10, tmpl_a
# For 0xfffffffc: c.nop, addi x10 across the top (0xfffffffe to 0x1), c.nop, return through x11
tmpl_b:
  .option push
  .option rvc
  c.nop
  .option pop
  addi x10, x10, 1
  .option push
  .option rvc
  c.nop
  .option pop
  jalr x0, 0(x11)
