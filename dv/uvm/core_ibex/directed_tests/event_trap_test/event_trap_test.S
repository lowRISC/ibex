# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# Each word selects a response or an event at the data grant. Check trap
# addresses, the interrupted exception context and the status after return.

#include "riscv_test.h"
#include "test_macros.h"

  .section .text.init
  .option norvc
  j    debug_entry
  nop
  j    fail

RVTEST_RV32M
RVTEST_CODE_BEGIN
  .option norvc
  li   TESTNUM, 2
  la   t0, vector
  csrw mtvec, t0
  csrsi CSR_MNSTATUS, MNSTATUS_NMIE
  li   s0, 0x80080000
  li   s1, 0                     # Synchronous exceptions
  li   s2, 0                     # NMIs
  li   s3, 0                     # Timer interrupts
  li   s4, 0                     # Debug entries
  li   a0, 42

  li   s5, CAUSE_LOAD_ACCESS
  la   s6, bad_load
  addi s7, s0, 4
bad_load:
  lw   a0, 4(s0)
  li   t0, 1
  bne  s1, t0, fail
  li   t0, 42
  bne  a0, t0, fail

  li   TESTNUM, 3
  li   s5, CAUSE_STORE_ACCESS
  la   s6, bad_store
  addi s7, s0, 8
bad_store:
  sw   a0, 8(s0)
  li   t0, 2
  bne  s1, t0, fail
  li   t0, 1
  bne  s2, t0, fail

  li   TESTNUM, 4
  li   t0, 0x80
  csrw mie, t0
  csrsi mstatus, 8
  sw   zero, 20(s0)
1:
  beqz s3, 1b
  csrci mstatus, 8

  li   TESTNUM, 5
  sw   zero, 24(s0)
1:
  beqz s4, 1b
  li   t0, 1
  bne  s3, t0, fail
  bne  s4, t0, fail

  # Fetch is paused during this store and the masked interrupt is dropped.
  li   TESTNUM, 6
  sw   zero, 28(s0)
1:
  csrr t0, mip
  andi t0, t0, 8
  bnez t0, 1b

  li   TESTNUM, 7
  lw   a0, 12(s0)
  li   t0, 2
1:
  bltu s2, t0, 1b
  bne  s2, t0, fail
  li   t0, 42
  bne  a0, t0, fail
  j    pass

  TEST_PASSFAIL

.balign 256
vector:
  j    trap
  .rept 6
  j    fail
  .endr
  j    timer
  .rept 23
  j    fail
  .endr
  j    nmi

trap:
  csrr t1, mcause
  bne  t1, s5, fail
  beqz s1, check_fault
  # NMI while the store fault handler waits for its own store response.
  sw   zero, 16(s0)
1:
  beqz s2, 1b
check_fault:
  csrr t1, mcause
  bne  t1, s5, fail
  csrr t1, mtval
  bne  t1, s7, fail
  csrr t1, mepc
  bne  t1, s6, fail
  addi t1, t1, 4
  csrw mepc, t1
  addi s1, s1, 1
  mret

timer:
  csrr t1, mcause
  li   t2, 0x80000007
  bne  t1, t2, fail
  csrw mie, zero
  csrr t1, mip
  andi t1, t1, 8
  beqz t1, fail
  addi s3, s3, 1
  mret

nmi:
  csrr t3, CSR_MNCAUSE
  bnez s2, integrity
  li   t4, 0x8000001f
  bne  t3, t4, fail
  li   t4, 1
  bne  s1, t4, fail
  j    nmi_return
integrity:
  li   t4, 0xffffffe0
  bne  t3, t4, fail
  csrr t3, CSR_MNVAL
  addi t4, s0, 12
  bne  t3, t4, fail
nmi_return:
  addi s2, s2, 1
  MNRET

debug_entry:
  csrr t5, dcsr
  srli t5, t5, 6
  andi t5, t5, 7
  li   t6, 3
  bne  t5, t6, fail
  sw   zero, 32(s0)
  addi s4, s4, 1
  dret

RVTEST_CODE_END
  .data
RVTEST_DATA_BEGIN
  TEST_DATA
RVTEST_DATA_END
