# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# CHERIoT mode from reset: AUIPCC and AUICGP at the edges of the representable window, with
# expected values from CHERIoT-Sail. Both add imm << 11 to the address of PCC or CGP (c3). The
# result keeps the tag only inside the window [base, base + 2^(9+E)), and AUICGP also clears it for
# a sealed CGP. The authorities here are 4088 bytes long (E = 3), so the window is 4096 bytes.

#include "cheriot_macros.h"

#define LEN 4088

  .option norelax

# x14 holds the number of the failing check.
.macro check cond, rs1, rs2
  addi x14, x14, 1
  \cond \rs1, \rs2, fail
.endm

.macro la_hi rd, label
  lui \rd, %hi(\label)
  addi \rd, \rd, %lo(\label)
.endm

# AUICGP uses opcode 0x7b; imm20 is the raw field (0xfffff is -1)
.macro auicgp_raw cd, imm20; .insn u 0x7b, \cd, \imm20; .endm

# Checks the tag and address of \cap against \tag and x1
.macro check_cap cap, tag
  cgetaddr x15, \cap
  check bne, x15, x1
  cgettag x15, \cap
  li x1, \tag
  check bne, x15, x1
.endm

# Checks that \cap has the bounds of x12: base x4 and length LEN
.macro check_bounds cap
  cgetbase x15, \cap
  check bne, x15, x4
  cgetlen x15, \cap
  li x1, LEN
  check bne, x15, x1
.endm

# CGP = x12 at base + \off, then AUICGP x10 with \imm20; expects address base + \addr and \tag
.macro auicgp_case off, imm20, addr, tag
  li x15, \off
  add x15, x15, x4
  csetaddr x3, x12, x15
  auicgp_raw x10, \imm20
  li x1, \addr
  add x1, x1, x4
  check_cap x10, \tag
.endm

  .section .text.init
  .globl _start
  .option norvc
  # No trap is expected
  j fail

  .org 0x80
_start:
  li x14, 0
  # Any trap fails the test
  auipc x8, 0
  la_hi x1, fail
  csetaddr x1, x8, x1
  cspecialw SCR_MTCC, x1

  # x12 = the memory root bounded to [buf, buf + LEN), x4 = buf
  cspecialr x12, SCR_MTDC
  la_hi x4, buf
  csetaddr x12, x12, x4
  li x15, LEN
  csetboundsexact x12, x12, x15
  cgettag x15, x12
  li x1, 1
  check bne, x15, x1
  check_bounds x12

  # 1. AUICGP inside and outside the window
  auicgp_case 0, 0, 0, 1
  check_bounds x10
  auicgp_case 0, 1, 2048, 1
  check_bounds x10
  auicgp_case 2047, 1, 4095, 1
  check_bounds x10
  auicgp_case 2048, 1, 4096, 0
  auicgp_case 0, 2, 4096, 0
  auicgp_case 2048, 0xfffff, 0, 1
  check_bounds x10
  auicgp_case 2047, 0xfffff, -1, 0

  # 2. AUICGP with a sealed CGP clears the tag, also with an offset of 0
  cspecialr x9, SCR_MSCRATCHC
  li x15, 9
  csetaddr x9, x9, x15
  cseal x11, x12, x9
  cgettag x15, x11
  li x1, 1
  check bne, x15, x1
  cmove x3, x11
  auicgp_raw x10, 0
  mv x1, x4
  check_cap x10, 0
  auicgp_raw x10, 1
  li x1, 2048
  add x1, x1, x4
  check_cap x10, 0

  # 3. AUIPCC in a PCC bounded to [r_pcc, r_pcc + LEN): run r_code at r_pcc + 2040 and come back
  #    through x13
  la_hi x15, r_pcc
  csetaddr x11, x8, x15
  li x15, LEN
  csetboundsexact x11, x11, x15
  la_hi x15, r_code
  csetaddr x11, x11, x15
  auipc x13, 0
  la_hi x15, ret_pcc
  csetaddr x13, x13, x15
  jalr x0, 0(x11)
  j fail
ret_pcc:
  la_hi x4, r_pcc
  # At r_pcc + 2040, -1: r_pcc - 8, outside
  li x1, -8
  add x1, x1, x4
  check_cap x5, 0
  # At r_pcc + 2044, +1: r_pcc + 4092, inside
  li x1, 4092
  add x1, x1, x4
  check_cap x6, 1
  check_bounds x6
  # At r_pcc + 2048, +1: r_pcc + 4096, outside
  li x1, 4096
  add x1, x1, x4
  check_cap x7, 0
  # At r_pcc + 2052, -1: r_pcc + 4, inside
  li x1, 4
  add x1, x1, x4
  check_cap x9, 1
  check_bounds x9

  cheriot_test_end TEST_PASS
fail:
  cheriot_test_end TEST_FAIL

  .balign 4096
r_pcc:
  j fail
  .org r_pcc + 2040
r_code:
  auipc x5, 0xfffff
  auipc x6, 1
  auipc x7, 1
  auipc x9, 0xfffff
  jalr x0, 0(x13)
  j fail

  .data
  .balign 8
buf:
  .word 0, 0
