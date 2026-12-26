# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# CHERIoT mode from reset: the Zcb instructions, which the opentitan configuration decodes in
# CHERIoT mode. Each is an existing instruction with fixed operands (Zc specification, and
# CHERIoT-Sail decodes it so): c.lbu/c.lhu/c.lh/c.sb/c.sh are lbu/lhu/lh/sb/sh, authorised by the
# capability in rs1', c.zext.b is andi 0xff, c.sext.b/c.zext.h/c.sext.h are the Zbb forms, c.not is
# xori -1 and c.mul is mul. A Zcb load or store through an untagged capability, one outside its
# bounds or one without load or store permission faults with mcause 28 and mtval
# (rs1' << 5) | cause, and writes nothing. An integer result clears the tag of rd'.
#
# buf = 7f 80 ff 01 | ff 7f 00 80 | a5 a5 a5 a5 | 5a 5a 5a 5a; cs0 (x8) is MTDC bounded to it.

#include "cheriot_macros.h"

#define CAUSE_BOUNDS 0x01
#define CAUSE_TAG 0x02
#define CAUSE_LD 0x12
#define CAUSE_SD 0x13
#define PERM_LD 0x20
#define PERM_SD 0x04

# Zcb encodings from the Zc specification; register operands are numbers 8-15.
.macro c_lbu rd, uimm, rs1
  .hword 0x8000 | ((\rs1 - 8) << 7) | ((\uimm & 1) << 6) | (((\uimm >> 1) & 1) << 5) | ((\rd - 8) << 2)
.endm
.macro c_lhu rd, uimm, rs1
  .hword 0x8400 | ((\rs1 - 8) << 7) | (((\uimm >> 1) & 1) << 5) | ((\rd - 8) << 2)
.endm
.macro c_lh rd, uimm, rs1
  .hword 0x8440 | ((\rs1 - 8) << 7) | (((\uimm >> 1) & 1) << 5) | ((\rd - 8) << 2)
.endm
.macro c_sb rs2, uimm, rs1
  .hword 0x8800 | ((\rs1 - 8) << 7) | ((\uimm & 1) << 6) | (((\uimm >> 1) & 1) << 5) | ((\rs2 - 8) << 2)
.endm
.macro c_sh rs2, uimm, rs1
  .hword 0x8c00 | ((\rs1 - 8) << 7) | (((\uimm >> 1) & 1) << 5) | ((\rs2 - 8) << 2)
.endm
.macro c_unary rd, op;  .hword 0x9c61 | ((\rd - 8) << 7) | (\op << 2); .endm
.macro c_zext_b rd;     c_unary \rd, 0; .endm
.macro c_sext_b rd;     c_unary \rd, 1; .endm
.macro c_zext_h rd;     c_unary \rd, 2; .endm
.macro c_sext_h rd;     c_unary \rd, 3; .endm
.macro c_not rd;        c_unary \rd, 5; .endm
.macro c_mul rd, rs2;   .hword 0x9c41 | ((\rd - 8) << 7) | ((\rs2 - 8) << 2); .endm

# x4 holds the number of the failing check (x8-x15 are all Zcb operands).
.macro check cond, rs1, rs2
  addi x4, x4, 1
  \cond \rs1, \rs2, fail
.endm

# reg must hold value (x7 is scratch).
.macro expect reg, value
  li x7, \value
  check bne, \reg, x7
.endm

# The word at buf + off, read through cs0, must be value.
.macro buf_word off, value
  lw x6, \off(x8)
  expect x6, \value
.endm

# insn must fault with mtval and write nothing (the handler checks mcause, mtval and MEPCC).
.macro zcb_fault mtval, insn:vararg
  li x1, \mtval
  lui x2, %hi(1f)
  addi x2, x2, %lo(1f)
  li x3, 0
  addi x4, x4, 1
1:
  \insn
  li x7, 1
  bne x3, x7, fail
.endm

  .section .text.init
  .globl _start

# Traps go to the boot address (mtcc keeps mtvec's reset value). A trap must be a CHERI fault with
# mtval x1 at the PC in x2; it sets x3 and resumes past the 16-bit instruction.
trap_handler:
  csrr x5, mcause
  li x6, 28
  bne x5, x6, fail
  csrr x5, mtval
  bne x5, x1, fail
  cspecialr x5, SCR_MEPCC
  cgetaddr x6, x5
  bne x6, x2, fail
  li x3, 1
  cincaddrimm x5, x5, 2
  cspecialw SCR_MEPCC, x5
  mret

  .org 0x80
_start:
  li x4, 0
  li x3, 0
  # cs0 = MTDC over [buf, buf + 16), exact
  cspecialr x8, SCR_MTDC
  lui x6, %hi(buf)
  addi x6, x6, %lo(buf)
  csetaddr x8, x8, x6
  li x7, 16
  csetboundsexact x8, x8, x7
  cgettag x5, x8
  expect x5, 1
  cgetbase x5, x8
  check bne, x5, x6
  cgetlen x5, x8
  expect x5, 16

  # Loads: every offset, rd' and rs1' over x8-x15
  c_lbu 11, 0, 8
  expect x11, 0x7f
  c_lbu 12, 1, 8
  expect x12, 0x80
  c_lbu 13, 2, 8
  expect x13, 0xff
  c_lbu 15, 3, 8
  expect x15, 0x01
  c_lhu 10, 0, 8
  expect x10, 0x807f
  c_lhu 12, 2, 8
  expect x12, 0x01ff
  c_lh 13, 0, 8
  expect x13, 0xffff807f
  c_lh 15, 2, 8
  expect x15, 0x01ff
  cincaddrimm x14, x8, 4
  c_lh 11, 0, 14
  expect x11, 0x7fff
  c_lh 12, 2, 14
  expect x12, 0xffff8000
  c_lhu 13, 2, 14
  expect x13, 0x8000
  # A load clears the tag of rd'
  cmove x15, x8
  c_lbu 15, 1, 14
  cgettag x5, x15
  expect x5, 0
  expect x15, 0x7f
  cmove x10, x8
  c_lbu 11, 1, 10
  expect x11, 0x80
  cmove x11, x8
  c_lhu 15, 2, 11
  expect x15, 0x01ff
  cmove x12, x8
  c_lh 15, 0, 12
  expect x15, 0xffff807f
  cmove x9, x8
  c_lbu 11, 2, 9
  expect x11, 0xff
  c_lbu 14, 3, 14
  expect x14, 0x80

  # Stores through cs0 + 8, read back through cs0
  cincaddrimm x13, x8, 8
  li x12, 0x12345678
  c_sb 12, 3, 13
  buf_word 8, 0x78a5a5a5
  li x11, 0xffffffab
  c_sb 11, 0, 13
  buf_word 8, 0x78a5a5ab
  li x15, 0x00000001
  c_sb 15, 1, 13
  buf_word 8, 0x78a501ab
  c_sb 12, 2, 13
  buf_word 8, 0x787801ab
  li x11, 0x1234beef
  c_sh 11, 2, 13
  buf_word 8, 0xbeef01ab
  li x12, 0x87654321
  c_sh 12, 0, 13
  buf_word 8, 0xbeef4321
  buf_word 12, 0x5a5a5a5a
  buf_word 0, 0x01ff807f
  buf_word 4, 0x80007fff

  # Bounds: a capability over 2 bytes at buf
  li x7, 2
  csetboundsexact x14, x8, x7
  cgetlen x5, x14
  expect x5, 2
  c_lbu 11, 1, 14
  expect x11, 0x80
  li x11, 0x5a5a5a5a
  zcb_fault (14<<5)|CAUSE_BOUNDS, c_lbu 11, 3, 14
  expect x11, 0x5a5a5a5a
  zcb_fault (14<<5)|CAUSE_BOUNDS, c_lhu 11, 2, 14
  expect x11, 0x5a5a5a5a
  li x12, 0xcafe
  zcb_fault (14<<5)|CAUSE_BOUNDS, c_sh 12, 2, 14
  buf_word 0, 0x01ff807f

  # Tag: an untagged copy of cs0
  ccleartag x13, x8
  zcb_fault (13<<5)|CAUSE_TAG, c_lbu 11, 0, 13
  expect x11, 0x5a5a5a5a
  zcb_fault (13<<5)|CAUSE_TAG, c_sb 12, 0, 13
  buf_word 0, 0x01ff807f

  # Permissions: cs0 + 12 without load permission, then without store permission
  cincaddrimm x15, x8, 12
  li x7, ~PERM_LD
  candperm x15, x15, x7
  cgetperm x5, x15
  andi x6, x5, PERM_LD | PERM_SD
  expect x6, PERM_SD
  c_sb 12, 0, 15
  buf_word 12, 0x5a5a5afe
  zcb_fault (15<<5)|CAUSE_LD, c_lh 11, 0, 15
  expect x11, 0x5a5a5a5a
  cincaddrimm x15, x8, 12
  li x7, ~PERM_SD
  candperm x15, x15, x7
  cgetperm x5, x15
  andi x6, x5, PERM_LD | PERM_SD
  expect x6, PERM_LD
  c_lhu 11, 0, 15
  expect x11, 0x5afe
  zcb_fault (15<<5)|CAUSE_SD, c_sh 12, 0, 15
  buf_word 12, 0x5a5a5afe

  # Arithmetic at edge values
  li x11, 0xffffff80
  c_zext_b 11
  expect x11, 0x80
  li x10, 0x1234567f
  c_zext_b 10
  expect x10, 0x7f
  li x13, 0x80
  c_sext_b 13
  expect x13, 0xffffff80
  li x15, 0xffffff7f
  c_sext_b 15
  expect x15, 0x7f
  li x12, 0
  c_sext_b 12
  expect x12, 0
  li x12, 0xffff8000
  c_zext_h 12
  expect x12, 0x8000
  li x9, 0x1234ffff
  c_zext_h 9
  expect x9, 0xffff
  li x14, 0x8000
  c_sext_h 14
  expect x14, 0xffff8000
  li x15, 0xffff7fff
  c_sext_h 15
  expect x15, 0x7fff
  li x11, 0
  c_not 11
  expect x11, 0xffffffff
  li x12, 0x5a5a5a5a
  c_not 12
  expect x12, 0xa5a5a5a5
  # c.not of a tagged register clears the tag
  cmove x15, x8
  c_not 15
  cgettag x5, x15
  expect x5, 0
  not x6, x8
  check bne, x15, x6
  li x11, -3
  li x12, 7
  c_mul 11, 12
  expect x11, 0xffffffeb
  expect x12, 7
  li x13, 0x10001
  li x15, 0x10001
  c_mul 13, 15
  expect x13, 0x00020001
  li x15, 0x80000000
  li x13, -1
  c_mul 15, 13
  expect x15, 0x80000000
  li x8, 0xffff
  c_mul 8, 8
  expect x8, 0xfffe0001
  li x14, 0x12345678
  li x10, 0
  c_mul 14, 10
  expect x14, 0

pass:
  cheriot_test_end TEST_PASS
fail:
  cheriot_test_end TEST_FAIL

  .section .data
  .balign 16
buf:
  .byte 0x7f, 0x80, 0xff, 0x01
  .byte 0xff, 0x7f, 0x00, 0x80
  .word 0xa5a5a5a5
  .word 0x5a5a5a5a
