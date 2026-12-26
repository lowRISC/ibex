// Copyright lowRISC contributors.
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// CHERIoT instructions for directed tests, encoded with .insn (the toolchain
// has no CHERIoT mnemonics). Capability register cN is written as xN; an SCR
// number goes in the rs2 slot.

#ifndef CHERIOT_MACROS_H
#define CHERIOT_MACROS_H

// Assembler macros, not C: clang-format would join their lines.
// clang-format off

#include "ibex_macros.h"

#define SCR_MNTCC      20
#define SCR_MNSCRATCHC 22
#define SCR_MNEPCC     23
#define SCR_MTCC       28
#define SCR_MTDC       29
#define SCR_MSCRATCHC  30
#define SCR_MEPCC      31

// CSpecialRW, read only (cs1 = x0) and write only (cd = x0)
.macro cspecialr cd, scr;       .insn r 0x5b, 0, 0x01, \cd, x0, x\scr;   .endm
.macro cspecialw scr, cs1;      .insn r 0x5b, 0, 0x01, x0, \cs1, x\scr;  .endm

// Single source: funct7 0x7f, the field to read in the rs2 slot
.macro cgetperm rd, cs1;        .insn r 0x5b, 0, 0x7f, \rd, \cs1, x0;    .endm
.macro cgettype rd, cs1;        .insn r 0x5b, 0, 0x7f, \rd, \cs1, x1;    .endm
.macro cgetbase rd, cs1;        .insn r 0x5b, 0, 0x7f, \rd, \cs1, x2;    .endm
.macro cgetlen rd, cs1;         .insn r 0x5b, 0, 0x7f, \rd, \cs1, x3;    .endm
.macro cgettag rd, cs1;         .insn r 0x5b, 0, 0x7f, \rd, \cs1, x4;    .endm
.macro ccleartag cd, cs1;       .insn r 0x5b, 0, 0x7f, \cd, \cs1, x11;   .endm
.macro cgetaddr rd, cs1;        .insn r 0x5b, 0, 0x7f, \rd, \cs1, x15;   .endm
.macro cgethigh rd, cs1;        .insn r 0x5b, 0, 0x7f, \rd, \cs1, x23;   .endm
.macro crrl rd, rs1;            .insn r 0x5b, 0, 0x7f, \rd, \rs1, x8;    .endm
.macro cram rd, rs1;            .insn r 0x5b, 0, 0x7f, \rd, \rs1, x9;    .endm
.macro cmove cd, cs1;           .insn r 0x5b, 0, 0x7f, \cd, \cs1, x10;   .endm
.macro cgettop rd, cs1;         .insn r 0x5b, 0, 0x7f, \rd, \cs1, x24;   .endm

.macro candperm cd, cs1, rs2;   .insn r 0x5b, 0, 0x0d, \cd, \cs1, \rs2;  .endm
.macro csub rd, cs1, cs2;       .insn r 0x5b, 0, 0x14, \rd, \cs1, \cs2; .endm
.macro csethigh cd, cs1, rs2;   .insn r 0x5b, 0, 0x16, \cd, \cs1, \rs2; .endm
.macro csetaddr cd, cs1, rs2;   .insn r 0x5b, 0, 0x10, \cd, \cs1, \rs2;  .endm
.macro cincaddr cd, cs1, rs2;   .insn r 0x5b, 0, 0x11, \cd, \cs1, \rs2;  .endm
.macro csetbounds cd, cs1, rs2; .insn r 0x5b, 0, 0x08, \cd, \cs1, \rs2;  .endm
.macro csetboundsexact cd, cs1, rs2; .insn r 0x5b, 0, 0x09, \cd, \cs1, \rs2; .endm
.macro csetboundsrndn cd, cs1, rs2; .insn r 0x5b, 0, 0x0a, \cd, \cs1, \rs2; .endm
.macro cseal cd, cs1, cs2;      .insn r 0x5b, 0, 0x0b, \cd, \cs1, \cs2; .endm
.macro cunseal cd, cs1, cs2;    .insn r 0x5b, 0, 0x0c, \cd, \cs1, \cs2; .endm
.macro ctestsubset rd, cs1, cs2; .insn r 0x5b, 0, 0x20, \rd, \cs1, \cs2; .endm
.macro csetequalexact rd, cs1, cs2; .insn r 0x5b, 0, 0x21, \rd, \cs1, \cs2; .endm
.macro cincaddrimm cd, cs1, imm; .insn i 0x5b, 1, \cd, \cs1, \imm;       .endm
.macro csetboundsimm cd, cs1, imm; .insn i 0x5b, 2, \cd, \cs1, \imm;     .endm
// AUICGP: cd = c3 with its address plus imm20 << 11
.macro auicgp cd, imm20;        .insn u 0x7b, \cd, \imm20;              .endm

// Ends the test with TEST_PASS or TEST_FAIL. Stores need a capability in CHERIoT mode, so the
// signature is written through one derived from mtdc. Uses x1, x2, x3 and x15.
.macro cheriot_test_end result
  li x15, (\result << 8) | TEST_RESULT
  cspecialr x2, SCR_MTDC
  li x3, SIGNATURE_ADDR
  csetaddr x2, x2, x3
  li x1, (FINISHED_IRQ << 8) | CORE_STATUS
  sw x1, 0(x2)
  sw x15, 0(x2)
1:
  j 1b
.endm

// clang-format on

#endif  // CHERIOT_MACROS_H
