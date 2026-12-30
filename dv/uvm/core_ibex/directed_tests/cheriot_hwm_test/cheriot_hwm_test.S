# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# CHERIoT mode from reset: the stack high-water-mark CSRs mshwm and mshwmb, as in the CHERIoT ISA
# and CHERIoT-Sail. Both reset to 0 and have bits [3:0] hardwired to 0. A store whose address A
# lies in mshwmb <= A < mshwm lowers mshwm to A rounded down to 16 bytes; loads and stores outside
# that window leave it unchanged.

#include "cheriot_macros.h"

#define CSR_MSHWM  0xbc1
#define CSR_MSHWMB 0xbc2

# CLC and CSC: the RV64 load and store doubleword encodings
.macro clc cd, mem;  .insn i 0x03, 3, \cd, \mem;  .endm
.macro csc cs2, mem; .insn s 0x23, 3, \cs2, \mem; .endm

# x14 holds the number of the failing check.
.macro check cond, rs1, rs2
  addi x14, x14, 1
  \cond \rs1, \rs2, fail
.endm

.macro check_csr csr, value
  csrr x6, \csr
  li x7, \value
  check bne, x6, x7
.endm

# mshwm must hold B + off (B in x9).
.macro check_hwm off
  csrr x6, CSR_MSHWM
  li x7, \off
  add x7, x7, x9
  check bne, x6, x7
.endm

# csr = B + off
.macro set_csr csr, off
  li x7, \off
  add x7, x7, x9
  csrw \csr, x7
.endm

# The access insn (e.g. "sw x0,") through the memory root at B + off
.macro access off, insn:vararg
  li x7, \off
  add x7, x7, x9
  csetaddr x8, x10, x7
  \insn 0(x8)
.endm

  .section .text.init
  .globl _start

# Traps go to the boot address (mtcc keeps mtvec's reset value); no trap is expected.
trap_handler:
  j fail

  .org 0x80
_start:
  li x14, 0
  cspecialr x10, SCR_MTDC
  # B: a 256-byte-aligned window with room below it
  lui x9, %hi(win + 0x100)
  addi x9, x9, %lo(win + 0x100)

  # Reset values, then the legalisation of each kind of CSR write
  check_csr CSR_MSHWM, 0
  check_csr CSR_MSHWMB, 0
  li x7, 0x8000123f
  csrw CSR_MSHWMB, x7
  check_csr CSR_MSHWMB, 0x80001230
  li x7, -1
  csrw CSR_MSHWM, x7
  check_csr CSR_MSHWM, 0xfffffff0
  li x7, 0x10
  csrc CSR_MSHWM, x7
  check_csr CSR_MSHWM, 0xffffffe0
  csrrwi x11, CSR_MSHWM, 0x1f
  li x7, 0xffffffe0
  check bne, x11, x7
  check_csr CSR_MSHWM, 0x10
  csrsi CSR_MSHWMB, 7
  check_csr CSR_MSHWMB, 0x80001230
  csrwi CSR_MSHWMB, 0xf
  check_csr CSR_MSHWMB, 0

  # Window [B, B + 0x100): each store kind lowers the mark, rounded down to 16 bytes
  set_csr CSR_MSHWMB, 0
  set_csr CSR_MSHWM, 0x100
  access 0x84, sw x0,
  check_hwm 0x80
  access 0x90, sw x0,
  check_hwm 0x80
  access 0x7f, sb x0,
  check_hwm 0x70
  access 0x62, sh x0,
  check_hwm 0x60
  access 0x58, csc x0,
  check_hwm 0x50

  # Loads, a store below the window and one at the mark change nothing
  access 0x10, lw x11,
  check_hwm 0x50
  access 0x10, clc x11,
  check_hwm 0x50
  access -4, sw x0,
  check_hwm 0x50
  access 0x50, sb x0,
  check_hwm 0x50

  # One byte below the mark, then mshwmb itself; the window is then empty
  access 0x4f, sb x0,
  check_hwm 0x40
  access 0, sw x0,
  check_hwm 0
  access 0, sw x0,
  check_hwm 0

  # Window [B + 0x40, B + 0x100): stores below mshwmb and at or above mshwm
  set_csr CSR_MSHWMB, 0x40
  set_csr CSR_MSHWM, 0x100
  access 0x10, sb x0,
  access 0x30, csc x0,
  access 0x100, sh x0,
  access 0x108, csc x0,
  check_hwm 0x100

pass:
  cheriot_test_end TEST_PASS
fail:
  cheriot_test_end TEST_FAIL

  .section .data
  .balign 256
win:
  .space 0x300
