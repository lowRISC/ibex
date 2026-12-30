# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# RVTEST_CODE_BEGIN writes mtvec. Read it directly at reset instead.
# The bench uses the start of .text.init as the boot address. Ibex
# starts execution 128 bytes later and sets mtvec.MODE to vectored.

#include "riscv_test.h"
#include "test_macros.h"

  .section .text.init
  .globl _start
boot_vector:
  j    fail

  .org 0x80
_start:
  csrr t0, mtvec
  la   t1, boot_vector
  ori  t1, t1, 1
  bne  t0, t1, fail
  RVTEST_PASS
fail:
  RVTEST_FAIL

  .data
RVTEST_DATA_BEGIN
  TEST_DATA
RVTEST_DATA_END
