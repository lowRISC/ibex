# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# An unimplemented SCR is illegal even in debug mode. Only the debug
# exception vector can mark the read as trapped. Check the result after
# returning to the interrupted code.

#include "cheriot_macros.h"

  .section .text.init
  .globl _start
  .option norvc
  j    debug_entry
  nop
  j    debug_exception

  .org 0x80
_start:
  # Send ordinary traps to fail, away from the debug vectors.
  auipc x9, 0
  la   x5, fail
  csetaddr x5, x9, x5
  cspecialw SCR_MTCC, x5

  # The bench sends a single halt request after INITIALIZED.
  li   x10, 0
  li   x11, 100000
  cspecialr x6, SCR_MTDC
  li   x5, SIGNATURE_ADDR + 4
  csetaddr x6, x6, x5
  li   x5, (INITIALIZED << 8) | CORE_STATUS
  sw   x5, 0(x6)
wait_for_debug:
  bnez x10, resumed
  addi x11, x11, -1
  bnez x11, wait_for_debug
  j    fail

debug_entry:
  bnez x10, fail
  li   x10, 1
  cspecialr x5, 0
  j    fail

debug_exception:
  li   x5, 1
  bne  x10, x5, fail
  li   x10, 2
  dret

resumed:
  li   x5, 2
  bne  x10, x5, fail
  cheriot_test_end TEST_PASS
fail:
  cheriot_test_end TEST_FAIL
