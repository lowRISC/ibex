# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# Only ebreakm controls an M-mode ebreak. Set each bit separately so
# interchanging ebreakm and ebreaku also fails in the cosimulation.

#include "riscv_test.h"
#include "test_macros.h"

#define DBG_CAUSE_EBREAK  1
#define DBG_CAUSE_HALTREQ 3

  .section .text.init
  .option norvc
  j    debug_entry
  nop
  j    fail                  # Debug exception

RVTEST_RV32M
RVTEST_CODE_BEGIN

  # The bench requests a halt after INITIALIZED. The handler redirects
  # execution to the first ebreak. s0 tracks the expected entry.
  li   TESTNUM, 1
  li   s0, 1
  li   t0, SIGNATURE_ADDR + 4
  li   t1, (INITIALIZED << 8) | CORE_STATUS
  sw   t1, 0(t0)
  li   t2, 100000
1:
  addi t2, t2, -1
  bnez t2, 1b
  j    fail

enter_debug:
  ebreak
  j    fail
take_breakpoint:
  ebreak
  j    fail

debug_entry:
  csrr t0, dcsr
  srli t0, t0, 6
  andi t0, t0, 7
  li   t1, 1
  beq  s0, t1, halt
  li   t1, 2
  bne  s0, t1, fail

  li   TESTNUM, 3
  li   t1, DBG_CAUSE_EBREAK
  bne  t0, t1, fail
  csrr t0, dpc
  la   t1, enter_debug
  bne  t0, t1, fail

  li   t0, DCSR_EBREAKM
  csrc dcsr, t0
  li   t0, DCSR_EBREAKU
  csrs dcsr, t0
  la   t0, take_breakpoint
  csrw dpc, t0
  li   s0, 3
  dret

halt:
  li   TESTNUM, 2
  li   t1, DBG_CAUSE_HALTREQ
  bne  t0, t1, fail
  li   t0, DCSR_EBREAKU
  csrc dcsr, t0
  li   t0, DCSR_EBREAKM
  csrs dcsr, t0
  la   t0, enter_debug
  csrw dpc, t0
  li   s0, 2
  dret

mtvec_handler:
  li   TESTNUM, 4
  li   t1, 3
  bne  s0, t1, fail
  csrr t0, mcause
  li   t1, CAUSE_BREAKPOINT
  bne  t0, t1, fail
  csrr t0, mepc
  la   t1, take_breakpoint
  bne  t0, t1, fail
  j    pass

  TEST_PASSFAIL
RVTEST_CODE_END

  .data
RVTEST_DATA_BEGIN
  TEST_DATA
RVTEST_DATA_END
