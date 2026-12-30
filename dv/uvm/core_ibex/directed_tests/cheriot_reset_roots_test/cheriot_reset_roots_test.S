# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# CHERIoT mode from reset: every field of the root capabilities, with the reset values of
# CHERIoT-Sail (MTCC and PCC the executable root, MTDC the memory root, MScratchC the sealing root).

#include "cheriot_macros.h"

# CGetPerm bits: 0 GL, 1 LG, 2 SD, 3 LM, 4 SL, 5 LD, 6 MC, 7 SR, 8 EX, 9 US, 10 SE, 11 U0
#define PERMS_EXE  0x1eb
#define PERMS_MEM  0x07f
#define PERMS_SEAL 0xe01

# x14 holds the number of the failing check.
.macro check cond, rs1, rs2
  addi x14, x14, 1
  \cond \rs1, \rs2, fail
.endm

# A root: tagged, unsealed, base 0, length 2^32 (CGetLen saturates), permissions \perms.
.macro check_root cap, perms
  cgettag x6, \cap
  li x7, 1
  check bne, x6, x7
  cgettype x6, \cap
  check bne, x6, x0
  cgetbase x6, \cap
  check bne, x6, x0
  cgetlen x6, \cap
  li x7, -1
  check bne, x6, x7
  cgetperm x6, \cap
  li x7, \perms
  check bne, x6, x7
.endm

  .section .text.init
  .globl _start

# Traps go to the boot address (mtcc keeps mtvec's reset value); no trap is expected.
trap_handler:
  j fail

  .org 0x80
_start:
  li x14, 0

  cspecialr x8, SCR_MTCC
  check_root x8, PERMS_EXE

  cspecialr x8, SCR_MTDC
  check_root x8, PERMS_MEM
  cgetaddr x6, x8
  check bne, x6, x0

  cspecialr x8, SCR_MSCRATCHC
  check_root x8, PERMS_SEAL
  cgetaddr x6, x8
  check bne, x6, x0

  # AUIPCC with offset 0 returns PCC with its address
  auipc x8, 0
  check_root x8, PERMS_EXE

pass:
  cheriot_test_end TEST_PASS
fail:
  cheriot_test_end TEST_FAIL
