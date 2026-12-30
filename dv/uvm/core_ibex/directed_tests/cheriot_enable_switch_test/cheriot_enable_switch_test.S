# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# Starts in RISC-V mode with cheriot_enable_i Off. The program checks RISC-V mode, writes to
# TRIGGER_ADDR, and the bench raises the pin (+cheriot_enable_on_write). From then on auipc is
# AUIPCC and gives a tagged capability; the auipc before the switch left an untagged value.
# A failure before the switch cannot write the signature (CSpecialR is illegal in RISC-V mode),
# so it ends in a timeout.

#include "cheriot_macros.h"

#define TRIGGER_ADDR 0x80200000

# x14 holds the number of the failing check.
.macro check cond, rs1, rs2
  addi x14, x14, 1
  \cond \rs1, \rs2, fail
.endm

  .section .text.init
  .globl _start

# Traps go to the boot address; none is expected.
trap_handler:
  j fail

  .org 0x80
_start:
  li x14, 0
  # RISC-V mode: arithmetic, a store and load back, and AUIPC
  li x5, 42
  li x6, 58
  add x7, x5, x6
  li x8, 100
  check bne, x7, x8
  lui x9, %hi(var)
  addi x9, x9, %lo(var)
  li x6, 0xdead
  sw x6, 0(x9)
  lw x7, 0(x9)
  check bne, x6, x7
  auipc x8, 0

  # The bench raises the pin a few cycles after this write; the nops cover the pipeline.
  li x5, TRIGGER_ADDR
  sw x0, 0(x5)
  .rept 30
  nop
  .endr

  # CHERIoT mode: auipc is AUIPCC, and the value written before the switch has no tag
  auipc x10, 0
  cgettag x5, x10
  li x6, 1
  check bne, x5, x6
  cgettag x5, x8
  check bne, x5, x0

pass:
  cheriot_test_end TEST_PASS
fail:
  cheriot_test_end TEST_FAIL

  .section .data
  .balign 4
var:
  .word 0
