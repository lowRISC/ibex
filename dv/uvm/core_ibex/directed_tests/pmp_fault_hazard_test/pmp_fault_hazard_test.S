# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# Put a younger instruction directly behind a denied load or store. The
# access must take the trap and the younger instruction must be squashed.

#include "riscv_test.h"
#include "test_macros.h"

# t0 is both the load destination and an operand of dependent instructions.
# Check the sentinels again after returning, including the faulting load's rd.
.macro pair access, next:vararg
  addi TESTNUM, TESTNUM, 1
  la   s0, resume\@
  la   s1, fault\@
fault\@:
  \access t0, 0(s2)
  \next
  j    fail
resume\@:
  bne  t0, s3, fail
  bne  t1, s4, fail
  lw   t3, 0(s5)
  bne  t3, s4, fail
  csrr t3, mscratch
  bnez t3, fail
.endm

.macro sweep access, cause
  li   s6, \cause
  pair \access, add  t1, t0, t2
  pair \access, add  t1, t2, t2
  pair \access, mul  t1, t0, t2
  pair \access, mul  t1, t2, t2
  pair \access, div  t1, t0, t2
  pair \access, div  t1, t2, t2
  pair \access, beq  t0, s3, fail
  pair \access, beq  t2, t2, fail
  pair \access, jal  t1, fail
  pair \access, jalr t1, 0(t0)
  pair \access, jalr t1, 0(s3)
  pair \access, lw   t1, 0(t0)
  pair \access, lw   t1, 4(s5)
  pair \access, sw   t0, 0(s5)
  pair \access, csrw mscratch, t0
  pair \access, csrr t1, mscratch
  pair \access, fence
  pair \access, fence.i
  pair \access, ecall
  pair \access, ebreak
  pair \access, mret
  pair \access, wfi
  pair \access, .2byte 0
  pair \access, .word 0x0000000b
  pair \access, csrw mvendorid, t0
  pair \access, csrr t1, dcsr
.endm

RVTEST_RV32M
RVTEST_CODE_BEGIN
  .option norvc
  li   TESTNUM, 2
  la   t0, mtvec_handler
  csrw mtvec, t0
  csrw mscratch, zero
  li   s7, 0
  la   s2, denied
  srli t0, s2, 2
  csrw pmpaddr0, t0
  li   t0, PMP_L | PMP_NA4
  csrw pmpcfg0, t0
  csrr t1, pmpcfg0
  bne  t0, t1, fail

  la   s3, bad_jump
  li   s4, 0x13579bdf
  la   s5, sentinel
  sw   s4, 0(s5)
  mv   t0, s3
  mv   t1, s4
  li   t2, 3
  sweep lw, CAUSE_LOAD_ACCESS
  sweep sw, CAUSE_STORE_ACCESS
  li   t3, 52
  bne  s7, t3, fail
  j    pass

.balign 4
bad_jump:
  j    fail
  TEST_PASSFAIL

.balign 256
mtvec_handler:
  csrr t3, mepc
  bne  t3, s1, fail
  csrr t3, mcause
  bne  t3, s6, fail
  csrr t3, mtval
  bne  t3, s2, fail
  addi s7, s7, 1
  csrw mepc, s0
  mret
RVTEST_CODE_END

  .data
RVTEST_DATA_BEGIN
  TEST_DATA
.balign 4
denied:   .word 0
sentinel: .word 0
          .word 42
RVTEST_DATA_END
