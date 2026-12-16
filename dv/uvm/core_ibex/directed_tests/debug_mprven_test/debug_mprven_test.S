# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# This test verifies that `mstatus.MPRV` is ignored in debug mode when
# `dcsr.mprven` is unset, and that it takes effect again once debug mode is
# left.

#include "riscv_test.h"
#include "test_macros.h"
#include "custom_macros.h"
#include "ibex_macros.h"

#define DCSR_MPRVEN (1<<4)

# DmHaltAddr is the start of .text.init and DmExceptionAddr 8 bytes later.
# The reset code of RVTEST_CODE_BEGIN starts at offset 0x80.
  .section .text.init
  .option push
  .option norvc
  j    debug_entry
  nop
  j    debug_entry_exception
  .option pop

RVTEST_RV32M
RVTEST_CODE_BEGIN

  RESET_PMP

  # Set mstatus.MPRV=1 and MPP=U
  li    t0, MSTATUS_MPRV
  csrs  mstatus, t0
  li    t0, MSTATUS_MPP
  csrc  mstatus, t0

  # Default test result to 0 and trigger debug mode
  li    s1, 0
  wfi
  beqz  s1, done

  # Try the same read (now outside debug mode) and expect a trap
  la    t0, test_word
  lw    t1, 0(t0)
  li    s1, 0
  j     done

debug_entry:
  # The test relies on `dcsr.mprven` being `0`
  csrr  t0, dcsr
  andi  t0, t0, DCSR_MPRVEN
  bnez  t0, debug_entry_exception

  # Read `test_word` (which should be accessible in M-mode)
  la    t0, test_word
  lw    t1, 0(t0)
  li    s1, 1
  dret

debug_entry_exception:
  # PMP had denied the access (debug mode incorrectly used U-mode privilege) or
  # the `dcsr.mprven` assumption does not hold.
  li    s1, 0
  dret

mtvec_handler:
  csrr  t0, mcause
  li    t1, CAUSE_LOAD_ACCESS
  beq   t0, t1, done
  li    s1, 0
  j     done

done:
  # Restore MPRV=0 so RVTEST_FAIL/PASS's own memory access doesn't get blocked too
  li    t0, MSTATUS_MPRV
  csrc  mstatus, t0

  beqz  s1, fail
  j     pass

  TEST_PASSFAIL

RVTEST_CODE_END

  .data
  .balign 4
test_word:
  .word 0xA1A1A1A1

  .data
RVTEST_DATA_BEGIN
TEST_DATA
RVTEST_DATA_END
