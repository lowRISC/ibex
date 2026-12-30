# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# CHERIoT mode from reset: zero-length and zero-permission capabilities, with expected values from
# CHERIoT-Sail. inCapBounds(c, addr, size) is base <= addr && addr + size <= top, so with a zero
# length (base = top) only a zero-sized check at the base passes; the address may move within the
# representable window and keep the tag, but every access of one byte or more fails the bounds
# check. Data accesses check the tag, then the
# permissions, then the bounds; mtval is the register number << 5 | the CHERI cause. CJALR does
# not check bounds, so a jump to a zero-length executable capability retires and the fetch at
# the target faults against PCC. Zero-length or permission-less sealing authorities make CSeal
# and CUnseal clear the tag.

#include "cheriot_macros.h"

#define MSTATUS_MPP 0x1800
#define CAUSE_CHERI 28
#define MARKER 0x5a5a0000
#define STORE_DATA 0x12345678

# x14 holds the number of the failing check.
.macro check cond, rs1, rs2
  addi x14, x14, 1
  \cond \rs1, \rs2, fail
.endm

.macro check_tag reg, val
  cgettag x15, \reg
  li x1, \val
  check bne, x15, x1
.endm

# CLC and CSC use the RV64 LD and SD encodings
.macro clc cd, mem;  .insn i 0x03, 3, \cd, \mem;  .endm
.macro csc cs2, mem; .insn s 0x23, 3, \cs2, \mem; .endm

.macro la_hi rd, label
  lui \rd, %hi(\label)
  addi \rd, \rd, %lo(\label)
.endm

# \insn must raise a CHERI exception with \mtval at its own address. Loads into x15 must leave it.
.macro probe mtval, insn:vararg
  li x15, STORE_DATA
  la_hi x4, done\@
  addi x3, x3, 1
at\@:
  \insn
done\@:
  li x1, STORE_DATA
  check bne, x15, x1
  check bne, x2, x3
  li x15, CAUSE_CHERI
  check bne, x5, x15
  li x15, \mtval
  check bne, x6, x15
  cgetaddr x15, x7
  la_hi x1, at\@
  check bne, x15, x1
.endm

  .section .text.init
  .globl _start
  .option norvc

# Traps go to the boot address. Keeps mcause in x5, mtval in x6 and MEPCC in x7, counts in x2
# and resumes at the address in x4 through MTCC, as MEPCC may be untagged. Uses only x1.
trap_handler:
  csrr x5, mcause
  csrr x6, mtval
  cspecialr x7, SCR_MEPCC
  addi x2, x2, 1
  li x1, MSTATUS_MPP
  csrs mstatus, x1
  cspecialr x1, SCR_MTCC
  csetaddr x1, x1, x4
  cspecialw SCR_MEPCC, x1
  mret

  .org 0x80
_start:
  li x14, 0
  li x2, 0
  li x3, 0
  la_hi x4, fail
  # x13 = the memory root at obj; marker words where the faulting stores point
  cspecialr x13, SCR_MTDC
  la_hi x15, obj
  csetaddr x13, x13, x15
  li x1, MARKER
  sw x1, 0(x13)
  sw x1, 16(x13)
  sw x1, 20(x13)
  sw x1, 32(x13)

  # x8 = Z: zero length at obj + 16
  cincaddrimm x8, x13, 16
  csetbounds x8, x8, x0
  check_tag x8, 1
  cgetlen x15, x8
  check bne, x15, x0
  la_hi x1, obj+16
  cgetbase x15, x8
  check bne, x15, x1
  cgettop x15, x8
  check bne, x15, x1
  cgetperm x15, x8
  li x1, 0x7f
  check bne, x15, x1

  # x9 = ZE: zero length at the end of P = [obj, obj + 32); one byte there is out of bounds
  li x1, 32
  csetboundsexact x9, x13, x1
  cincaddrimm x9, x9, 32
  li x1, 1
  csetbounds x11, x9, x1
  check_tag x11, 0
  csetbounds x9, x9, x0
  check_tag x9, 1
  la_hi x1, obj+32
  cgetbase x15, x9
  check bne, x15, x1
  cgetlen x15, x9
  check bne, x15, x0

  # x10 = NP: no permissions, full bounds
  candperm x10, x13, x0
  check_tag x10, 1
  cgetperm x15, x10
  check bne, x15, x0
  cgetlen x15, x10
  li x1, 0xffffffff
  check bne, x15, x1

  # Bounds on Z: every form with length 0 keeps the tag; length 1 or an address above top clears it
  csetbounds x11, x8, x0
  check_tag x11, 1
  csetboundsexact x11, x8, x0
  check_tag x11, 1
  csetboundsimm x11, x8, 0
  check_tag x11, 1
  csetboundsrndn x11, x8, x0
  check_tag x11, 1
  li x1, 1
  csetbounds x11, x8, x1
  check_tag x11, 0
  cincaddrimm x11, x8, 1
  csetbounds x11, x11, x0
  check_tag x11, 0

  # Representable window of Z (E = 0): [base, base + 512)
  cincaddrimm x11, x8, 1
  check_tag x11, 1
  cincaddrimm x11, x8, -1
  check_tag x11, 0
  la_hi x1, obj+16+511
  csetaddr x11, x8, x1
  check_tag x11, 1
  la_hi x1, obj+16+512
  csetaddr x11, x8, x1
  check_tag x11, 0

  # NP stays permission-less and tagged
  li x1, 16
  csetbounds x11, x10, x1
  check_tag x11, 1
  cgetperm x15, x11
  check bne, x15, x0
  li x1, 0xfff
  candperm x11, x10, x1
  cgetperm x15, x11
  check bne, x15, x0
  check_tag x11, 1

  # Sealing: x12 = the sealing root at otype 9
  cspecialr x12, SCR_MSCRATCHC
  li x1, 9
  csetaddr x12, x12, x1
  cseal x11, x8, x12
  check_tag x11, 1
  cgettype x15, x11
  li x1, 9
  check bne, x15, x1
  cunseal x11, x11, x12
  check_tag x11, 1
  cgetlen x15, x11
  check bne, x15, x0
  # A zero-length or permission-less authority fails without a trap
  csetbounds x1, x12, x0
  cseal x11, x13, x1
  check_tag x11, 0
  cseal x11, x13, x12
  csetbounds x1, x12, x0
  cunseal x11, x11, x1
  check_tag x11, 0
  candperm x1, x12, x0
  cseal x11, x13, x1
  check_tag x11, 0
  cseal x11, x13, x12
  candperm x1, x12, x0
  cunseal x11, x11, x1
  check_tag x11, 0
  cseal x11, x10, x12
  check_tag x11, 1

  # Accesses through Z (x8), ZE (x9) and NP (x10)
  probe 0x101, lw x15, 0(x8)
  probe 0x101, lb x15, 0(x8)
  probe 0x101, sw x15, 0(x8)
  probe 0x101, sb x15, 0(x8)
  probe 0x101, clc x11, 0(x8)
  probe 0x101, csc x15, 0(x8)
  probe 0x121, lw x15, 0(x9)
  probe 0x121, sw x15, 0(x9)
  probe 0x152, lw x15, 0(x10)
  probe 0x153, sw x15, 0(x10)
  probe 0x152, clc x11, 0(x10)
  probe 0x153, csc x15, 0(x10)
  # Both faults: the permission wins; untagged: the tag wins
  candperm x11, x8, x0
  probe 0x172, lw x15, 0(x11)
  probe 0x173, sw x15, 0(x11)
  ccleartag x11, x8
  probe 0x162, lw x15, 0(x11)

  # CJALR to a zero-length executable capability retires; the fetch faults against PCC with
  # MEPCC at the target and untagged
  cspecialr x12, SCR_MTCC
  la_hi x1, zx_target
  csetaddr x12, x12, x1
  csetbounds x12, x12, x0
  la_hi x4, after_zx
  addi x3, x3, 1
  jalr x0, 0(x12)
  j fail
  .balign 4
zx_target:
  j fail
after_zx:
  check bne, x2, x3
  li x15, CAUSE_CHERI
  check bne, x5, x15
  li x15, 0x401
  check bne, x6, x15
  cgetaddr x15, x7
  la_hi x1, zx_target
  check bne, x15, x1
  check_tag x7, 0

  # CJALR to a permission-less capability faults at the jump
  cspecialr x12, SCR_MTCC
  la_hi x1, npx_target
  csetaddr x12, x12, x1
  candperm x12, x12, x0
  probe 0x191, jalr x0, 0(x12)
  j after_npx
npx_target:
  j fail
after_npx:

  # No faulting store wrote memory
  li x1, MARKER
  lw x15, 0(x13)
  check bne, x15, x1
  lw x15, 16(x13)
  check bne, x15, x1
  lw x15, 20(x13)
  check bne, x15, x1
  lw x15, 32(x13)
  check bne, x15, x1
  check bne, x2, x3

  cheriot_test_end TEST_PASS
fail:
  cheriot_test_end TEST_FAIL

  .data
  .balign 64
obj:
  .fill 64, 1, 0
