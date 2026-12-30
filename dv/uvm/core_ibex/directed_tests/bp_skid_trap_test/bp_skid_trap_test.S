# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
#
# With the branch predictor on, a trapping instruction (ecall or illegal, at 4- and 2-byte
# alignment) is followed by a backward, predicted-taken beq; the handler must run before the beq.
# TEST_FAIL gp: the case (the beq ran first), 10 + case (wrong mcause), 20 + case (the beq fell
# through), 99 (handler count not 64). s5 holds the expected mcause (0 while the reset code runs).

#include "riscv_test.h"
#include "test_macros.h"

.macro TRAP_CASE n, trap_insn, offset, cause
  li    TESTNUM, \n
  li    s5, \cause
  li    s2, 0
  j     3f
2:
  beqz  s2, fail                 # the branch ran before the handler
  j     4f
  .balign 4
3:
  .if \offset
  c.nop
  .endif
  \trap_insn
  beq   zero, zero, 2b           # backward: predicted taken
  li    TESTNUM, 20 + \n
  j     fail
4:
.endm

.macro ECALL_INSN
  ecall
.endm
# csrw cycle, zero: a write to a read-only CSR, one 32-bit illegal instruction
.macro ILLEGAL_INSN
  .word 0xc0001073
.endm

RVTEST_RV32M
RVTEST_CODE_BEGIN

  la    t0, mtvec_handler        # trap_vector would end the test on ecall
  csrw  mtvec, t0
  li    s3, 0                    # handler count
  li    s4, 16                   # rounds: the fetch latency decides if the beq meets a stall
round:
  .option push
  .option rvc
  TRAP_CASE 1, ECALL_INSN, 0, CAUSE_MACHINE_ECALL
  TRAP_CASE 2, ECALL_INSN, 1, CAUSE_MACHINE_ECALL
  TRAP_CASE 3, ILLEGAL_INSN, 0, CAUSE_ILLEGAL_INSTRUCTION
  TRAP_CASE 4, ILLEGAL_INSN, 1, CAUSE_ILLEGAL_INSTRUCTION
  .option pop
  addi  s4, s4, -1
  bnez  s4, round

  li    TESTNUM, 99
  li    t0, 64
  bne   s3, t0, fail
  j     pass

  TEST_PASSFAIL

.balign 256
mtvec_handler:
  csrr  t0, mcause
  bnez  s5, 1f
  # The reset code's PMP set-up traps when PMPEnable is 0: step over it.
  li    t1, CAUSE_ILLEGAL_INSTRUCTION
  bne   t0, t1, fail
  j     2f
1:
  beq   t0, s5, 3f
  addi  TESTNUM, TESTNUM, 10
  j     fail
3:
  li    s2, 1
  addi  s3, s3, 1
2:
  csrr  t0, mepc
  addi  t0, t0, 4
  csrw  mepc, t0
  mret

RVTEST_CODE_END

  .data
RVTEST_DATA_BEGIN
  TEST_DATA
RVTEST_DATA_END
