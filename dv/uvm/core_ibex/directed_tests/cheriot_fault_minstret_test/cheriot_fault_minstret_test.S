# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# A faulting instruction does not retire. Between the counter reads only
# the first read and the three instructions at the trap vector retire.
# Save the fault PC before replacing mepcc with the resume capability.

#include "cheriot_macros.h"

#define SCR_MSCRATCHC 30
#define MCAUSE_CHERI 28
#define MCAUSE_ILLEGAL 2

  .option norvc
  .option norelax
  .section .text.init
  .globl _start

# mtcc points to the boot address. x9 holds the code root.
  cspecialr x12, SCR_MEPCC
  cspecialw SCR_MEPCC, x13
  mret

.macro code_cap cd, label
  la   \cd, \label
  csetaddr \cd, x9, \cd
.endm

.macro check_fault site, cause
  sub  x14, x14, x8
  li   x5, 4
  bne  x14, x5, fail
  csrr x5, mcause
  li   x6, \cause
  bne  x5, x6, fail
  cgetaddr x5, x12
  la   x6, \site
  bne  x5, x6, fail
.endm

  .org 0x80
_start:
  auipc x9, 0
  code_cap x13, after_jump
  li   x10, 0x80000000
  csrr x8, minstret
bad_jump:
  .hword 0x8502              # c.jr x10 through an untagged capability
  .hword 0x0001              # c.nop for alignment
  j    fail
after_jump:
  csrr x14, minstret
  check_fault bad_jump, MCAUSE_CHERI

  # Without permission to access system registers, read the user
  # counter alias. Return through x13 to restore that permission.
  code_cap x13, after_denied
  code_cap x10, restricted
  li   x5, 0xf7f
  candperm x10, x10, x5
  jr   x10
restricted:
  csrr x8, instret
denied_read:
  cspecialr x15, SCR_MSCRATCHC
  j    fail
after_denied:
  csrr x14, minstret
  check_fault denied_read, MCAUSE_CHERI

  code_cap x13, after_illegal
  csrr x8, minstret
illegal_read:
  cspecialr x15, 0
  j    fail
after_illegal:
  csrr x14, minstret
  check_fault illegal_read, MCAUSE_ILLEGAL

  cheriot_test_end TEST_PASS
fail:
  cheriot_test_end TEST_FAIL
