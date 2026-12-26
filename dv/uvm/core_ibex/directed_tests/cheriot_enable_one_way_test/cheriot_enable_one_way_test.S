# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# Must fail. cheriot_enable_i is one-way: once On it must stay On until reset, and the core checks
# this with the CheriotEnableOneWaySwitch assertion. The program switches to CHERIoT mode as
# cheriot_enable_switch_test does, then writes DISABLE_ADDR and the bench lowers the pin
# (+cheriot_disable_on_write). The run stops at the assertion; if it does not fire, the program
# ends with TEST_PASS in RISC-V mode and expected_failure grades the run as failed.

#include "cheriot_macros.h"

#define ENABLE_ADDR  0x80200000
#define DISABLE_ADDR 0x80200010

# x14 holds the number of the failing check.
.macro check cond, rs1, rs2
  addi x14, x14, 1
  \cond \rs1, \rs2, fail
.endm

# Ends the test from RISC-V mode, where stores need no capability.
.macro rv_test_end result
  li x2, SIGNATURE_ADDR
  li x1, (FINISHED_IRQ << 8) | CORE_STATUS
  sw x1, 0(x2)
  li x1, (\result << 8) | TEST_RESULT
  sw x1, 0(x2)
1:
  j 1b
.endm

  .section .text.init
  .globl _start

# Traps go to the boot address; none is expected.
trap_handler:
  j fail

  .org 0x80
_start:
  li x14, 0
  li x5, ENABLE_ADDR
  sw x0, 0(x5)
  .rept 30
  nop
  .endr

  # CHERIoT mode: auipc is AUIPCC
  auipc x10, 0
  cgettag x5, x10
  li x6, 1
  check bne, x5, x6

  # The bench lowers the pin a few cycles after this write, which the assertion must catch.
  # In CHERIoT mode the store needs a capability: the memory root in MTDC.
  cspecialr x11, SCR_MTDC
  li x5, DISABLE_ADDR
  csetaddr x11, x11, x5
  sw x0, 0(x11)
  .rept 30
  nop
  .endr
  rv_test_end TEST_PASS

fail:
  rv_test_end TEST_FAIL
