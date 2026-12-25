# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# Runs cm.push, cm.pop, cm.popretz and cm.popret with every rlist and spimm and checks each
# against the Zc specification (Zcmp chapter), not against the RTL:
#   - rlist 4..14 saves {ra}, {ra, s0}, ... {ra, s0-s9}; rlist 15 saves {ra, s0-s11};
#   - RV32 stack_adj_base is 16 for rlist 4-7, 32 for 8-11, 48 for 12-14 and 64 for 15, and
#     stack_adj = stack_adj_base + 16 * spimm;
#   - push stores the last register of the list at sp - 4 and works down to ra, then
#     sp -= stack_adj; pop loads the same slots from sp + stack_adj, then sp += stack_adj;
#   - popretz then sets a0 = 0; popret and popretz then return to the loaded ra.
# Each of these 192 cases checks sp, every saved or loaded register and the registers outside
# the list by value, a0 and a1, the return, the saved slots after a pop, and the frame padding
# and 16 bytes on each side, which hold a pattern that a stray store would overwrite. A few more
# cases put a DIV directly before the Zcmp instruction. Two cases run Zcmp instructions back to
# back, with frames that make each instruction's effect visible.
#
# The encodings are raw halfwords because the pinned toolchain has no Zcmp. The co-simulation
# is off because it does not enable Zcmp.
#
# Register use:
#   ra, sp, s0-s11, a0, a1  under test
#   gp (TESTNUM)  on failure: case * 100 + check; 1 if a check was skipped; 2 on a trap
#   tp            number of checks executed
#   t4            case number, for the trace
#   t0-t2, a2-a4  scratch; t3 links fill_stack; a7 holds the return label of popret(z)
#   t5, t6        used by the trap vector of riscv_test.h
#
# Build-time switches that show the checks can fail:
#   -DZCMP_INJECT_FAIL      the first push case expects ra one too high: gp = 102
#   -DZCMP_INJECT_LIVENESS  one more check is expected than assembled: gp = 1

#include "riscv_test.h"

#define ZVAL(c, r) (0x50000000 + ((c) << 8) + (r))
#define ZPOI(c, r) (0xA0000000 + ((c) << 8) + (r))
#define ZPAT       0x3C5AC3A5

#define ENC_PUSH(rl, si)    (0xB802 | ((rl) << 4) | ((si) << 2))
#define ENC_POP(rl, si)     (0xBA02 | ((rl) << 4) | ((si) << 2))
#define ENC_POPRETZ(rl, si) (0xBC02 | ((rl) << 4) | ((si) << 2))
#define ENC_POPRET(rl, si)  (0xBE02 | ((rl) << 4) | ((si) << 2))

#ifdef ZCMP_INJECT_FAIL
#define ZINJ 1
#else
#define ZINJ 0
#endif

#define KPOP     0
#define KPOPRETZ 1
#define KPOPRET  2

# fill_stack writes the pattern to [stack_mid + FILL_LO, stack_mid + FILL_HI)
#define FILL_LO  (-128)
#define FILL_HI  16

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

# reg == reg
.macro CHECK_REG reg, ref
  CK_NEXT
  beq     \reg, \ref, .Lok\@
  j       fail
.Lok\@:
.endm

# Reached only if a popret or popretz did not return. Not counted as an executed check.
.macro FAIL_HERE
  .set ZCK, ZCK + 1
  li      gp, ZCASE * 100 + ZCK
  j       fail
.endm

# Every word in [stack_mid + lo, stack_mid + hi) still holds addr ^ ZPAT.
.macro CHECK_PAT lo, hi
  CK_NEXT
  la      t0, stack_mid + (\lo)
  la      t1, stack_mid + (\hi)
  li      t2, ZPAT
.Lloop\@:
  bgeu    t0, t1, .Lok\@
  lw      a2, 0(t0)
  xor     a3, t0, t2
  bne     a2, a3, .Lbad\@
  addi    t0, t0, 4
  j       .Lloop\@
.Lbad\@:
  j       fail
.Lok\@:
.endm

# ZN = number of registers in rlist, ZADJ = stack_adj
.macro SET_FRAME rlist, spimm
  .if \rlist == 15
    .set ZN, 13
    .set ZADJ, 64
  .else
    .set ZN, \rlist - 3
    .if \rlist < 8
      .set ZADJ, 16
    .elseif \rlist < 12
      .set ZADJ, 32
    .else
      .set ZADJ, 48
    .endif
  .endif
  .set ZADJ, ZADJ + 16 * \spimm
.endm

# ra, s0-s11, a0, a1 = ZVAL(case, xreg)
.macro LOAD_VALS
  .irp xr, 1,8,9,18,19,20,21,22,23,24,25,26,27,10,11
    li      x\xr, ZVAL(ZCASE, \xr)
  .endr
.endm

# ra, s0-s11, a0, a1 still hold ZVAL(case, xreg)
.macro CHECK_VALS
  .irp xr, 1,8,9,18,19,20,21,22,23,24,25,26,27,10,11
    CHECK_IMM x\xr, ZVAL(ZCASE, \xr)
  .endr
.endm

# ra, s0-s11 = ZPOI(case, xreg)
.macro LOAD_POIS
  .irp xr, 1,8,9,18,19,20,21,22,23,24,25,26,27
    li      x\xr, ZPOI(ZCASE, \xr)
  .endr
.endm

# A DIV of about 35 cycles, placed directly before a Zcmp instruction.
.macro LONG_DIV
  li      t0, 0x7ffffff1
  li      t2, 3
  div     t0, t0, t2
.endm

.macro PUSH_CASE rlist, spimm, div=0
  CASE_BEGIN
  SET_FRAME \rlist, \spimm
  jal     t3, fill_stack
  la      sp, stack_mid
  LOAD_VALS
  .if \div
    LONG_DIV
  .endif
  .hword  ENC_PUSH(\rlist, \spimm)
  la      t0, stack_mid - ZADJ
  CHECK_REG sp, t0
  # register k of the list (ra = 0) is at old_sp - 4 * (N - k) = sp + ADJ - 4 * (N - k)
  .set ZK, 0
  .irp xr, 1,8,9,18,19,20,21,22,23,24,25,26,27
    .if ZK < ZN
      .set ZOFF, ZADJ - 4 * (ZN - ZK)
      lw      t0, ZOFF(sp)
      .if (ZCASE == 1) && (ZK == 0)
        CHECK_IMM t0, (ZVAL(ZCASE, \xr) + ZINJ)
      .else
        CHECK_IMM t0, ZVAL(ZCASE, \xr)
      .endif
    .endif
    .set ZK, ZK + 1
  .endr
  # push changes no register but sp
  CHECK_VALS
  # nothing written below the saved registers or at and above the old sp
  CHECK_PAT -ZADJ-16, -4*ZN
  CHECK_PAT 0, 16
.endm

.macro POP_CASE kind, rlist, spimm, div=0
  CASE_BEGIN
  SET_FRAME \rlist, \spimm
  jal     t3, fill_stack
  la      sp, stack_mid - ZADJ
  la      a7, .Lret\@
  # the frame: ZVAL per register; for popret and popretz the ra slot holds the return label
  .set ZK, 0
  .irp xr, 1,8,9,18,19,20,21,22,23,24,25,26,27
    .if ZK < ZN
      .set ZOFF, ZADJ - 4 * (ZN - ZK)
      .if (ZK == 0) && (\kind != KPOP)
        sw      a7, ZOFF(sp)
      .else
        li      t0, ZVAL(ZCASE, \xr)
        sw      t0, ZOFF(sp)
      .endif
    .endif
    .set ZK, ZK + 1
  .endr
  LOAD_POIS
  li      a0, ZVAL(ZCASE, 10)
  li      a1, ZVAL(ZCASE, 11)
  .if \div
    LONG_DIV
  .endif
  .if \kind == KPOP
    .hword  ENC_POP(\rlist, \spimm)
  .elseif \kind == KPOPRETZ
    .hword  ENC_POPRETZ(\rlist, \spimm)
    FAIL_HERE
  .else
    .hword  ENC_POPRET(\rlist, \spimm)
    FAIL_HERE
  .endif
.Lret\@:
  la      t0, stack_mid
  CHECK_REG sp, t0
  # the listed registers loaded, the others unchanged
  .set ZK, 0
  .irp xr, 1,8,9,18,19,20,21,22,23,24,25,26,27
    .if ZK < ZN
      .if (ZK == 0) && (\kind != KPOP)
        CHECK_REG x\xr, a7
      .else
        CHECK_IMM x\xr, ZVAL(ZCASE, \xr)
      .endif
    .else
      CHECK_IMM x\xr, ZPOI(ZCASE, \xr)
    .endif
    .set ZK, ZK + 1
  .endr
  .if \kind == KPOPRETZ
    CHECK_REG a0, zero
  .else
    CHECK_IMM a0, ZVAL(ZCASE, 10)
  .endif
  CHECK_IMM a1, ZVAL(ZCASE, 11)
  # pop stores nothing: the saved slots, the padding and the words around the frame are unchanged
  .set ZK, 0
  .irp xr, 1,8,9,18,19,20,21,22,23,24,25,26,27
    .if ZK < ZN
      .set ZOFF, -4 * (ZN - ZK)
      lw      t0, ZOFF(sp)
      .if (ZK == 0) && (\kind != KPOP)
        CHECK_REG t0, a7
      .else
        CHECK_IMM t0, ZVAL(ZCASE, \xr)
      .endif
    .endif
    .set ZK, ZK + 1
  .endr
  CHECK_PAT -ZADJ-16, -4*ZN
  CHECK_PAT 0, 16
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

# Fill [stack_mid + FILL_LO, stack_mid + FILL_HI) with addr ^ ZPAT. Link t3.
fill_stack:
    la      t0, stack_mid + FILL_LO
    la      t1, stack_mid + FILL_HI
    li      t2, ZPAT
1:  xor     a2, t0, t2
    sw      a2, 0(t0)
    addi    t0, t0, 4
    bltu    t0, t1, 1b
    jr      t3

fail:
    RVTEST_FAIL

zcmp_start:
# cm.push: every rlist with every spimm
.irp rl, 4,5,6,7,8,9,10,11,12,13,14,15
  .irp si, 0,1,2,3
    PUSH_CASE \rl, \si
  .endr
.endr
# directly after a DIV
    PUSH_CASE  4, 0, 1
    PUSH_CASE  9, 2, 1
    PUSH_CASE 15, 3, 1

# cm.pop, cm.popretz and cm.popret: every rlist with every spimm for each form
.irp kd, KPOP,KPOPRETZ,KPOPRET
  .irp rl, 4,5,6,7,8,9,10,11,12,13,14,15
    .irp si, 0,1,2,3
      POP_CASE \kd, \rl, \si
    .endr
  .endr
.endr
# directly after a DIV: each form with rlist 4 and with a longer list
    POP_CASE KPOP,     15, 3, 1
    POP_CASE KPOPRETZ,  4, 0, 1
    POP_CASE KPOPRET,   9, 1, 1
    POP_CASE KPOPRETZ, 10, 2, 1
    POP_CASE KPOPRET,   4, 1, 1
    POP_CASE KPOP,      4, 2, 1

# Back to back: push {ra, s0-s2}, -48; push {ra, s0-s1}, -16; pop {ra, s0-s1}, 16;
# pop {ra}, 48. The inner frame is rewritten between the pushes and the pops, so s0 and s1 come
# from the inner pop and ra from the outer pop, which loads the slot where the outer push saved s2.
    CASE_BEGIN
    jal     t3, fill_stack
    la      sp, stack_mid
    LOAD_VALS
    .hword  ENC_PUSH(7, 2)
    .hword  ENC_PUSH(6, 0)
    la      t0, stack_mid - 64
    CHECK_REG sp, t0
    .irp k, 0,1,2
      lw      t0, (4 + 4 * \k)(sp)         # inner frame: ra, s0, s1
      .if \k == 0
        CHECK_IMM t0, ZVAL(ZCASE, 1)
      .else
        CHECK_IMM t0, ZVAL(ZCASE, 7 + \k)
      .endif
    .endr
    .irp k, 0,1,2,3
      lw      t0, (48 + 4 * \k)(sp)        # outer frame: ra, s0, s1, s2 below stack_mid
      .if \k == 0
        CHECK_IMM t0, ZVAL(ZCASE, 1)
      .elseif \k == 3
        CHECK_IMM t0, ZVAL(ZCASE, 18)
      .else
        CHECK_IMM t0, ZVAL(ZCASE, 7 + \k)
      .endif
    .endr
    .irp k, 0,1,2
      li      t0, ZPOI(ZCASE, 40 + \k)
      sw      t0, (4 + 4 * \k)(sp)
    .endr
    LOAD_POIS
    .hword  ENC_POP(6, 0)
    .hword  ENC_POP(4, 2)
    la      t0, stack_mid
    CHECK_REG sp, t0
    CHECK_IMM ra, ZVAL(ZCASE, 18)
    CHECK_IMM s0, ZPOI(ZCASE, 41)
    CHECK_IMM s1, ZPOI(ZCASE, 42)
    .irp xr, 18,19,20,21,22,23,24,25,26,27
      CHECK_IMM x\xr, ZPOI(ZCASE, \xr)
    .endr

# Back to back: push {ra, s0}, -32; popretz {ra}, 32. The pop loads ra from the slot where the
# push saved s0, which holds the return label, so it returns there only if it loaded ra.
    CASE_BEGIN
    jal     t3, fill_stack
    la      sp, stack_mid
    LOAD_VALS
    la      ra, .Lb2_bad
    la      s0, .Lb2_ret
    .hword  ENC_PUSH(5, 1)
    .hword  ENC_POPRETZ(4, 1)
.Lb2_bad:
    FAIL_HERE
.Lb2_ret:
    la      t0, .Lb2_ret
    CHECK_REG ra, t0
    CHECK_REG s0, t0
    la      t0, stack_mid
    CHECK_REG sp, t0
    CHECK_REG a0, zero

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
    .balign 16
    .space  512
stack_mid:
    .space  512
RVTEST_DATA_END
