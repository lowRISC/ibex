# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# Runs cm.mvsa01 and cm.mva01s with every pair of s-register specifiers and checks each against
# the Zc specification (Zcmp chapter), not against the RTL:
#   - the specifiers r1s and r2s name s0, s1 for 0, 1 and s2..s7 for 2..7;
#   - cm.mvsa01 copies a0 to r1s and a1 to r2s; r1s == r2s is reserved and not used here;
#   - cm.mva01s copies r1s to a0 and r2s to a1; r1s == r2s is allowed.
# Each case checks a0, a1 and s0-s7 by value. Three more cases of each instruction load the
# first move's source in the instruction just before it, with a value it did not hold, so a move
# that reads the old value fails. One case runs cm.mvsa01 and cm.mva01s back to back.
#
# The encodings are raw halfwords because the pinned toolchain has no Zcmp. The co-simulation
# is off because it does not enable Zcmp.
#
# Register use:
#   s0-s7, a0, a1  under test
#   gp (TESTNUM)   on failure: case * 100 + check; 1 if a check was skipped; 2 on a trap
#   tp             number of checks executed
#   t4             case number, for the trace
#   t0, t1, a2-a4  scratch
#   t5, t6         used by the trap vector of riscv_test.h
#
# Build-time switches that show the checks can fail:
#   -DZCMP_INJECT_FAIL      the first case expects s0 one too high: gp = 103
#   -DZCMP_INJECT_LIVENESS  one more check is expected than assembled: gp = 1

#include "riscv_test.h"

#define ZVAL(c, r) (0x50000000 + ((c) << 8) + (r))
#define ZPOI(c, r) (0xA0000000 + ((c) << 8) + (r))

#define ENC_MVSA01(r1, r2)  (0xAC22 | ((r1) << 7) | ((r2) << 2))
#define ENC_MVA01S(r1, r2)  (0xAC62 | ((r1) << 7) | ((r2) << 2))

#ifdef ZCMP_INJECT_FAIL
#define ZINJ 1
#else
#define ZINJ 0
#endif

.set ZCASE, 0
.set ZCK, 0
.set ZNCHECK, 0

# Check helpers. Every CHECK_* counts once in ZNCHECK (assembly) and in tp (run time).
.macro CASE_BEGIN
  .set ZCASE, ZCASE + 1
  .set ZCK, 0
  li      t4, ZCASE
.endm

.macro CK_NEXT
  .set ZCK, ZCK + 1
  .set ZNCHECK, ZNCHECK + 1
  addi    tp, tp, 1
  li      gp, ZCASE * 100 + ZCK
.endm

# reg == immediate (reg must not be t1)
.macro CHECK_IMM reg, val
  CK_NEXT
  li      t1, \val
  beq     \reg, t1, .Lok\@
  j       fail
.Lok\@:
.endm

# s0-s7 = ZPOI(case, xreg)
.macro LOAD_S07_POI
  .irp xr, 8,9,18,19,20,21,22,23
    li      x\xr, ZPOI(ZCASE, \xr)
  .endr
.endm

# Each of s0-s7 holds ZPOI(case, xreg), except x\d1 = v1 and x\d2 = v2 (d2 wins if equal).
.macro CHECK_S07 d1, v1, d2, v2
  .irp xr, 8,9,18,19,20,21,22,23
    .if \xr == \d2
      CHECK_IMM x\xr, \v2
    .elseif \xr == \d1
      CHECK_IMM x\xr, \v1
    .else
      CHECK_IMM x\xr, ZPOI(ZCASE, \xr)
    .endif
  .endr
.endm

# sym = x-register number of specifier idx
.macro SET_SX sym, idx
  .if \idx < 2
    .set \sym, 8 + \idx
  .else
    .set \sym, 16 + \idx
  .endif
.endm

# s-register named by specifier idx = word at 0(base)
.macro SREG_LW idx, base
  .if \idx == 0
    lw      s0, 0(\base)
  .elseif \idx == 1
    lw      s1, 0(\base)
  .elseif \idx == 2
    lw      s2, 0(\base)
  .elseif \idx == 3
    lw      s3, 0(\base)
  .elseif \idx == 4
    lw      s4, 0(\base)
  .elseif \idx == 5
    lw      s5, 0(\base)
  .elseif \idx == 6
    lw      s6, 0(\base)
  .else
    lw      s7, 0(\base)
  .endif
.endm

# ldhz = 1: a0, the first move's source, is loaded by the instruction just before.
.macro MVSA01_CASE r1, r2, ldhz=0
  CASE_BEGIN
  SET_SX  ZX1, \r1
  SET_SX  ZX2, \r2
  LOAD_S07_POI
  li      a0, ZVAL(ZCASE, 10)
  li      a1, ZVAL(ZCASE, 11)
  .if \ldhz
    la      t0, ldhz_word
    sw      a0, 0(t0)
    li      a0, 0
    lw      a0, 0(t0)
  .endif
  .hword  ENC_MVSA01(\r1, \r2)
  CHECK_IMM a0, ZVAL(ZCASE, 10)
  CHECK_IMM a1, ZVAL(ZCASE, 11)
  # r1s = a0, r2s = a1, the other six s-registers unchanged
  .set ZE1, ZVAL(ZCASE, 10)
  .if ZCASE == 1
    .set ZE1, ZE1 + ZINJ
  .endif
  CHECK_S07 ZX1, ZE1, ZX2, ZVAL(ZCASE, 11)
.endm

# ldhz = 1: the s-register named by r1, the first move's source, is loaded just before with
# ZLDV(case, xreg), a value it did not hold, so a move that reads the old value fails.
#define ZLDV(c, r) (0x30000000 + ((c) << 8) + (r))
.macro MVA01S_CASE r1, r2, ldhz=0
  CASE_BEGIN
  SET_SX  ZX1, \r1
  SET_SX  ZX2, \r2
  LOAD_S07_POI
  li      a0, ZVAL(ZCASE, 10)
  li      a1, ZVAL(ZCASE, 11)
  .set ZS1, ZPOI(ZCASE, ZX1)
  .if \ldhz
    .set ZS1, ZLDV(ZCASE, ZX1)
    la      t0, ldhz_word
    li      t1, ZS1
    sw      t1, 0(t0)
    SREG_LW \r1, t0
  .endif
  .set ZS2, ZPOI(ZCASE, ZX2)
  .if ZX2 == ZX1
    .set ZS2, ZS1
  .endif
  .hword  ENC_MVA01S(\r1, \r2)
  CHECK_IMM a0, ZS1
  CHECK_IMM a1, ZS2
  # s0-s7 unchanged, apart from the load
  CHECK_S07 ZX1, ZS1, ZX1, ZS1
.endm

# No linker relaxation: gp holds the check number, not the global pointer.
    .option norelax
RVTEST_RV32M
RVTEST_CODE_BEGIN
    li      tp, 0
    li      gp, 0
    j       zcmp_start

# Called from the trap vector of riscv_test.h. No trap is expected.
    .balign 4
    .globl mtvec_handler
mtvec_handler:
    csrr    a2, mcause
    csrr    a3, mepc
    csrr    a4, mtval
    li      gp, 2
    j       fail

fail:
    RVTEST_FAIL

zcmp_start:
# cm.mvsa01 for every pair with r1s != r2s
.irp r1, 0,1,2,3,4,5,6,7
  .irp r2, 0,1,2,3,4,5,6,7
    .if \r1 != \r2
      MVSA01_CASE \r1, \r2
    .endif
  .endr
.endr

# cm.mva01s for every pair
.irp r1, 0,1,2,3,4,5,6,7
  .irp r2, 0,1,2,3,4,5,6,7
    MVA01S_CASE \r1, \r2
  .endr
.endr

# the first move's source loaded by the instruction just before it
    MVSA01_CASE 0, 1, 1
    MVSA01_CASE 2, 7, 1
    MVSA01_CASE 5, 3, 1
    MVA01S_CASE 0, 1, 1
    MVA01S_CASE 6, 6, 1
    MVA01S_CASE 7, 2, 1

# back to back: cm.mvsa01 s3, s6; cm.mva01s s6, s3 swaps a0 and a1
    CASE_BEGIN
    LOAD_S07_POI
    li      a0, ZVAL(ZCASE, 10)
    li      a1, ZVAL(ZCASE, 11)
    .hword  ENC_MVSA01(3, 6)
    .hword  ENC_MVA01S(6, 3)
    CHECK_IMM a0, ZVAL(ZCASE, 11)
    CHECK_IMM a1, ZVAL(ZCASE, 10)
    CHECK_S07 19, ZVAL(ZCASE, 10), 22, ZVAL(ZCASE, 11)

# Every check above ran exactly once. This sits after all checks, so ZNCHECK is final here.
#ifdef ZCMP_INJECT_LIVENESS
    .set ZNCHECK, ZNCHECK + 1
#endif
    li      t0, ZNCHECK
    li      gp, 1
    bne     tp, t0, fail
    RVTEST_PASS

RVTEST_CODE_END

    .data
RVTEST_DATA_BEGIN
    .balign 4
ldhz_word:
    .word   0
RVTEST_DATA_END
