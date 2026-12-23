# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
#
# The Zbkb and Zbkx instructions of RV32BFull, which riscv-dv does not generate: zip, unzip,
# brev8, pack, packh, xperm4 and xperm8, with the co-simulation on.
#
# Expected values come from the ratified specification (RISC-V Bit-Manipulation ISA-extensions
# 1.0.0, Zbkb and Zbkx), computed independently of the RTL:
#   zip   rd[2i] = rs1[i], rd[2i+1] = rs1[i+16]          unzip  the inverse
#   brev8 bit order reversed inside each byte              pack   {rs2[15:0], rs1[15:0]}
#   packh {16'h0, rs2[7:0], rs1[7:0]}
#   xperm4 rd.nibble[i] = rs2.nibble[i] < 8 ? rs1.nibble[rs2.nibble[i]] : 0
#   xperm8 rd.byte[i]   = rs2.byte[i]   < 4 ? rs1.byte[rs2.byte[i]]     : 0
# xperm4 and xperm8 run with all selectors valid, some valid and none valid. unzip also runs on 0
# and on every single-bit operand, and a zip followed by an unzip must give the operand back.
#
# Reserved encodings: the Zbkb forms are the shfli/unshfli/grevi/gorci immediates fixed at
# 0x0F (zip/unzip), 0x07 (brev8, orc.b) and 0x18 (rev8). The other immediates are reserved and
# the specification leaves their behaviour open; Ibex raises an illegal instruction exception with
# mtval = the instruction and rd unwritten, and the test checks four. Encodings are .word,
# as the toolchain may lack the Zbk mnemonics:
#   zip    a2, a0      0x08F51613   unzip  a2, a0      0x08F55613   brev8  a2, a0  0x68755613
#   xperm4 a2, a0, a1  0x28B52633   xperm8 a2, a0, a1  0x28B54633   pack   a2, a0, a1 0x08B54633
#   packh  a2, a0, a1  0x08B57633
#   shfli  a2, a0, 8   0x08851613   unshfli a2, a0, 8  0x08855613
#   grevi  a2, a0, 1   0x68155613   gorci  a2, a0, 1   0x28155613
#
# Failure: TEST_FAIL with TESTNUM (gp):
#   1-2  zip (two operands)     3-4  unzip      5-6  brev8      7-9  xperm4      10-12, 17 xperm8
#   13   pack      18   packh   14   zip;unzip round trip (rd = rs1)
#   15   unzip(0) != 0          16   unzip(1 << b) != the spec's single bit (s4 = b): bit 2i
#                                    goes to i, bit 2i+1 to 16 + i
#   20-23 a reserved encoding did not trap with mcause 2 / mtval = it, or wrote a2
#   0x100 | code  an unexpected trap (wrong mcause or mtval, or a trap outside checks 20-23)
#
# -DZBK_INJECT_FAIL makes check 1 expect a wrong value, so the test fails with TESTNUM 1.

#include "riscv_test.h"
#include "test_macros.h"

#define POISON  0x0BADF00D
#define OPA     0x8E3C5A17
#define OPB     0x12345678

#ifdef ZBK_INJECT_FAIL
#define ZINJ 1
#else
#define ZINJ 0
#endif

#define ENC_ZIP     0x08F51613
#define ENC_UNZIP   0x08F55613
#define ENC_BREV8   0x68755613
#define ENC_XPERM4  0x28B52633
#define ENC_XPERM8  0x28B54633
#define ENC_PACK    0x08B54633
#define ENC_PACKH   0x08B57633
#define ENC_SHFLI8  0x08851613
#define ENC_UNSHFL8 0x08855613
#define ENC_GREVI1  0x68155613
#define ENC_GORCI1  0x28155613

# a2 := op(a0, a1) for the instruction word \enc; a2 must equal \exp.
.macro RCHECK code, enc, a, b, exp
  li    TESTNUM, \code
  li    a0, \a
  li    a1, \b
  li    a2, POISON
  .word \enc
  li    t1, \exp
  bne   a2, t1, fail
.endm

# One reserved encoding: the handler sets s1 when it sees mcause 2 with mtval = \enc (in s3).
.macro ILLEGAL_CHECK code, enc
  li    TESTNUM, \code
  li    s1, 0
  li    s3, \enc
  li    a0, OPA
  li    a2, POISON
  .word \enc
  beqz  s1, fail
  li    t1, POISON
  bne   a2, t1, fail
.endm

  .option norvc
  .option norelax

RVTEST_RV32M
RVTEST_CODE_BEGIN

  # ---- Zbkb ----
  RCHECK 1,  ENC_ZIP,    OPA, 0,          (0x91EC0BB5 ^ ZINJ)
  RCHECK 2,  ENC_ZIP,    OPB, 0,          0x131C1F60
  RCHECK 3,  ENC_UNZIP,  OPA, 0,          0xB63126C7
  RCHECK 4,  ENC_UNZIP,  OPB, 0,          0x141646EC
  RCHECK 5,  ENC_BREV8,  OPA, 0,          0x713C5AE8
  RCHECK 6,  ENC_BREV8,  OPB, 0,          0x482C6A1E
  RCHECK 13, ENC_PACK,   OPA, OPB,        0x56785A17
  RCHECK 18, ENC_PACKH,  OPA, OPB,        0x00007817

  # ---- Zbkx: all selectors valid (every gen_xperm_n[i] takes its true part), mixed, none ----
  RCHECK 7,  ENC_XPERM4, OPA, 0x76543210, OPA
  RCHECK 8,  ENC_XPERM4, OPA, 0x0F1E2D3C, 0x7010A050
  RCHECK 9,  ENC_XPERM4, OPA, 0x89ABCDEF, 0x00000000
  RCHECK 10, ENC_XPERM8, OPA, 0x03020100, OPA
  RCHECK 11, ENC_XPERM8, OPA, 0x00010302, 0x175A8E3C
  RCHECK 12, ENC_XPERM8, OPA, 0x04FF0280, 0x00003C00
  RCHECK 17, ENC_XPERM8, OPA, 0x04FF0580, 0x00000000

  # ---- zip then unzip gives the operand back (rd of the first is rs1 of the second) ----
  li    TESTNUM, 14
  li    a0, OPA
  .word ENC_ZIP
  mv    a0, a2
  .word ENC_UNZIP
  li    t1, OPA
  bne   a2, t1, fail

  # ---- unzip of 0 and of each single-bit operand ----
  li    TESTNUM, 15
  li    a0, 0
  li    a2, POISON
  .word ENC_UNZIP
  bnez  a2, fail
  li    TESTNUM, 16
  li    s4, 0                       # b
1:
  li    a0, 1
  sll   a0, a0, s4
  li    a2, POISON
  .word ENC_UNZIP
  srli  t2, s4, 1                   # expected: 1 << (b/2 + 16 * (b & 1))
  andi  t3, s4, 1
  slli  t3, t3, 4
  add   t2, t2, t3
  li    t1, 1
  sll   t1, t1, t2
  bne   a2, t1, fail
  addi  s4, s4, 1
  li    t3, 32
  blt   s4, t3, 1b

  # ---- Reserved immediates of the Zbkb/Zbb forms ----
  ILLEGAL_CHECK 20, ENC_SHFLI8
  ILLEGAL_CHECK 21, ENC_UNSHFL8
  ILLEGAL_CHECK 22, ENC_GREVI1
  ILLEGAL_CHECK 23, ENC_GORCI1

  TEST_PASSFAIL

# RVTEST_CODE_BEGIN's trap_vector jumps here (t5, t6 are free): only checks 20-23 may trap.
mtvec_handler:
  li    t5, 20
  blt   TESTNUM, t5, 1f
  li    t5, 23
  bgt   TESTNUM, t5, 1f
  csrr  t5, mcause
  li    t6, CAUSE_ILLEGAL_INSTRUCTION
  bne   t5, t6, 1f
  csrr  t5, mtval
  bne   t5, s3, 1f
  li    s1, 1
  csrr  t5, mepc
  addi  t5, t5, 4
  csrw  mepc, t5
  mret
1:
  ori   TESTNUM, TESTNUM, 0x100
  j     fail

RVTEST_CODE_END

  .data
RVTEST_DATA_BEGIN
  TEST_DATA
RVTEST_DATA_END
