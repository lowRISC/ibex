# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# CHERIoT mode from reset: CRRL and CRAM at the exponent edges, as in CHERIoT-Sail (the exponent
# saturates from 15 to 24), and the allocator recipe they serve: CSetBoundsExact on a base aligned
# with CRAM and the length from CRRL keeps the tag, on the unaligned base it clears it.

#include "cheriot_macros.h"

# x14 holds the number of the failing check.
.macro check cond, rs1, rs2
  addi x14, x14, 1
  \cond \rs1, \rs2, fail
.endm

.macro check_len len, crrl_exp, cram_exp
  li x10, \len
  crrl x6, x10
  li x7, \crrl_exp
  check bne, x6, x7
  cram x6, x10
  li x7, \cram_exp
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

  check_len 0,          0,          0xffffffff
  check_len 16,         16,         0xffffffff
  check_len 511,        511,        0xffffffff
  check_len 512,        512,        0xfffffffe
  check_len 513,        514,        0xfffffffe
  # Rounding to 1024 overflows the mantissa at exponent 1, so the exponent becomes 2
  check_len 1023,       1024,       0xfffffffc
  check_len 0x12345,    0x12400,    0xffffff00
  check_len 0x400000,   0x400000,   0xffffc000
  check_len 0x800001,   0x1000000,  0xff000000
  # Rounding reaches 2^32 and wraps to 0
  check_len 0xffffffff, 0,          0xff000000

  # Allocator recipe for 0x12345 bytes at 0x80001237: base & CRAM, length CRRL
  li x10, 0x12345
  cram x11, x10
  crrl x12, x10
  li x13, 0x80001237
  and x13, x13, x11
  cspecialr x8, SCR_MTDC
  csetaddr x8, x8, x13
  csetboundsexact x8, x8, x12
  cgettag x6, x8
  li x7, 1
  check bne, x6, x7
  cgetbase x6, x8
  li x7, 0x80001200
  check bne, x6, x7
  cgetlen x6, x8
  li x7, 0x12400
  check bne, x6, x7

  # The same bounds on the unaligned base are not exact
  li x13, 0x80001237
  cspecialr x8, SCR_MTDC
  csetaddr x8, x8, x13
  csetboundsexact x8, x8, x12
  cgettag x6, x8
  check bne, x6, x0

pass:
  cheriot_test_end TEST_PASS
fail:
  cheriot_test_end TEST_FAIL
