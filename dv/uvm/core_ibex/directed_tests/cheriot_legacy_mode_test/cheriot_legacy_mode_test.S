# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# The CHERIoT build with cheriot_enable_i never raised behaves as a RISC-V core: integer loads,
# stores, AUIPC and JAL work as on RV32, and every CHERIoT-only encoding is an illegal
# instruction with the instruction in mtval and its destination register unchanged.

#include "riscv_test.h"
#include "test_macros.h"
#include "cheriot_macros.h"

# x14 holds the number of the failing check; in the sweep, the index of the failing slot.
.macro check cond, rs1, rs2
  addi x14, x14, 1
  \cond \rs1, \rs2, fail
.endm

# One slot per encoding: the encoding, then a jump to fail if it did not trap.
.set nslot, 0
.macro slot insn:vararg
  \insn
  j fail
  .set nslot, nslot + 1
.endm

RVTEST_RV64M
RVTEST_CODE_BEGIN

  li TESTNUM, 2
  li x14, 0

  # Integer loads and stores of each width, with sign and zero extension
  lui x9, %hi(var)
  addi x9, x9, %lo(var)
  li x5, 0x8badf00d
  sw x5, 0(x9)
  lw x6, 0(x9)
  check bne, x5, x6
  lh x6, 2(x9)
  li x7, 0xffff8bad
  check bne, x6, x7
  lhu x6, 2(x9)
  li x7, 0x8bad
  check bne, x6, x7
  lb x6, 0(x9)
  li x7, 0x0d
  check bne, x6, x7
  lbu x6, 3(x9)
  li x7, 0x8b
  check bne, x6, x7
  sh x0, 0(x9)
  sb x0, 3(x9)
  lw x6, 0(x9)
  li x7, 0x00ad0000
  check bne, x6, x7

  # AUIPC gives the PC and JAL links to the next instruction, both as plain integers
auipc_here:
  auipc x5, 0
  lui x6, %hi(auipc_here)
  addi x6, x6, %lo(auipc_here)
  check bne, x5, x6
  jal x5, jal_link
jal_link:
  lui x6, %hi(jal_link)
  addi x6, x6, %lo(jal_link)
  check bne, x5, x6

  # Sweep: x9 points at the slot that must trap; x5 must keep its value
  li x14, 0
  lui x9, %hi(sweep)
  addi x9, x9, %lo(sweep)
  li x5, 0x5a5a5a5a
  li x8, 0x5a5a5a5a

  .option push
  .option norvc
sweep:
  slot cspecialr x5, SCR_MTDC
  slot cspecialw SCR_MSCRATCHC, x6
  slot cgetperm x5, x6
  slot cgettype x5, x6
  slot cgetbase x5, x6
  slot cgetlen x5, x6
  slot cgettag x5, x6
  slot ccleartag x5, x6
  slot cgetaddr x5, x6
  slot cgethigh x5, x6
  slot crrl x5, x6
  slot cram x5, x6
  slot cmove x5, x6
  slot cgettop x5, x6
  slot candperm x5, x6, x7
  slot csub x5, x6, x7
  slot csethigh x5, x6, x7
  slot csetaddr x5, x6, x7
  slot cincaddr x5, x6, x7
  slot csetbounds x5, x6, x7
  slot csetboundsexact x5, x6, x7
  slot csetboundsrndn x5, x6, x7
  slot cseal x5, x6, x7
  slot cunseal x5, x6, x7
  slot ctestsubset x5, x6, x7
  slot csetequalexact x5, x6, x7
  slot cincaddrimm x5, x6, 16
  slot csetboundsimm x5, x6, 16
  slot auicgp x5, 1
  # CLC and CSC
  slot .insn i 0x03, 3, x5, 0(x9)
  slot .insn s 0x23, 3, x6, 0(x9)
sweep_end:
  .option pop

  li x7, nslot
  bne x14, x7, fail
  bne x5, x8, fail
  j pass

  TEST_PASSFAIL

# Each trap must be an illegal instruction at the slot, with the encoding in mtval.
  .balign 4
mtvec_handler:
  csrr x10, mcause
  li x11, CAUSE_ILLEGAL_INSTRUCTION
  bne x10, x11, fail
  csrr x10, mepc
  bne x10, x9, fail
  csrr x10, mtval
  lw x11, 0(x9)
  bne x10, x11, fail
  addi x14, x14, 1
  addi x9, x9, 8
  csrw mepc, x9
  mret

RVTEST_CODE_END

  .data
RVTEST_DATA_BEGIN

  .balign 4
var:
  .word 0
  TEST_DATA

RVTEST_DATA_END
