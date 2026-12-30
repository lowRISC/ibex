# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# After each halt the debugger increments a1, sets dcsr.prv and passes
# the expected ECALL cause in a2. Check the actual privilege on return.

#include "cheriot_macros.h"

  .section .text.init
  .option norvc
  .globl _start
trap:
  csrr t0, mcause
  bne  t0, a2, fail
#ifdef DM_CHERIOT
  cspecialr x5, SCR_MEPCC
  cincaddrimm x5, x5, 4
  cspecialw SCR_MEPCC, x5
#else
  csrr t0, mepc
  addi t0, t0, 4
  csrw mepc, t0
  li   t0, 0x1800
  csrs mstatus, t0
#endif
  li   a2, 0
  mret

  .org 0x80
_start:
  li   t0, 0x80080000
#ifdef DM_CHERIOT
  li   s1, 3                   # CHERIoT basic halt and resume in M mode
  cspecialr x2, SCR_MTDC
  csetaddr x2, x2, x5
#else
  li   s1, 0                   # RV32 exercises all four prv encodings
  mv   sp, t0
  # Deny the DM window even in M mode. Debug ROM and abstract command
  # accesses still have to work. Entry 1 lets U mode run the program.
  li   t0, (0x1a110000 >> 2) | 0x1ff
  csrw pmpaddr0, t0
  li   t0, -1
  csrw pmpaddr1, t0
  li   t0, 0x1f98
  csrw pmpcfg0, t0
  csrr t1, pmpcfg0
  bne  t0, t1, fail
  li   t0, 0x1a110380
  li   a2, 5
  lw   t1, 0(t0)
  bnez a2, fail
  csrr t1, mtval
  li   t0, 0x1a110380
  bne  t0, t1, fail

  # Establish the U-mode ECALL result independently of debug entry.
  la   t0, user
  csrw mepc, t0
  li   t0, 0x1800
  csrc mstatus, t0
  li   a2, 8
  mret
user:
  ecall
  bnez a2, fail
#endif

phase:
  li   s0, 13
  li   a0, 21
  li   a1, 42
  li   a2, 0
  sw   s1, 0(sp)
1:
  beqz a2, 1b
  li   t0, 13
  bne  s0, t0, fail
  li   t0, 21
  bne  a0, t0, fail
  li   t0, 43
  bne  a1, t0, fail
  ecall
  bnez a2, fail
  addi s1, s1, 1
  li   t0, 4
  bltu s1, t0, phase

#ifdef DM_CHERIOT
  cheriot_test_end TEST_PASS
fail:
  cheriot_test_end TEST_FAIL
#else
  li   t0, TEST_PASS
  j    finish
fail:
  li   t0, TEST_FAIL
finish:
  li   t1, SIGNATURE_ADDR
  li   t2, (FINISHED_IRQ << 8) | CORE_STATUS
  sw   t2, 0(t1)
  slli t0, t0, 8
  ori  t0, t0, TEST_RESULT
  sw   t0, 0(t1)
1:
  j    1b
#endif
