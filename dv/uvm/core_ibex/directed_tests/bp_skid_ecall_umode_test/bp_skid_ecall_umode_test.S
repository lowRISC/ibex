# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# With static branch prediction enabled, put a backward jump immediately after
# a U-mode ECALL.  The jump can occupy the predictor skid buffer while the
# older ECALL redirects.  It must be discarded: otherwise it runs before the
# M-mode handler and reaches stale_target with elevated privilege.

#include "riscv_test.h"
#include "test_macros.h"

RVTEST_RV32M
RVTEST_CODE_BEGIN
  la   t0, mtvec_handler
  csrw mtvec, t0

  li   TESTNUM, 1
  li   s4, 16                     # rounds: the fetch latency decides if the jump meets a stall
  la   t0, user_entry
  csrw mepc, t0
  li   t0, MSTATUS_MPP
  csrc mstatus, t0
  mret
  nop                            # keeps the jump below out of the MRET redirect
  j fail

.balign 4096
user_region:
stale_target:
  li   TESTNUM, 2
  j    fail

user_entry:
  ecall
  j    stale_target

user_resume:
  j    pass

.balign 256
mtvec_handler:
  csrr t0, mcause
  bnez TESTNUM, 1f
  # The reset code's PMP set-up traps when PMPEnable is 0: step over it.
  li   t1, CAUSE_ILLEGAL_INSTRUCTION
  bne  t0, t1, fail
  csrr t0, mepc
  addi t0, t0, 4
  csrw mepc, t0
  mret
1:
  li   t1, CAUSE_USER_ECALL
  bne  t0, t1, fail
  csrr t0, mepc
  la   t1, user_entry
  bne  t0, t1, fail
  # Back to the ECALL in U-mode for the next round, or on to user_resume after the last
  addi s4, s4, -1
  bnez s4, 2f
  la   t0, user_resume
  csrw mepc, t0
2:
  mret
  nop

  TEST_PASSFAIL
RVTEST_CODE_END

  .data
RVTEST_DATA_BEGIN
  TEST_DATA
RVTEST_DATA_END
