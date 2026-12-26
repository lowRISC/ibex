# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# The PMP has no effect in CHERIoT mode. In RISC-V mode the program locks three PMP entries with
# no permissions, over address 0, a data buffer and a code block, and checks that a load and a
# fetch there fault. It then writes TRIGGER_ADDR and the bench raises cheriot_enable_i
# (+cheriot_enable_on_write). PMP CSRs are illegal in CHERIoT mode, and the PMP sees address 0
# for every access there; loads, stores and fetches must still work. A failure before the switch
# cannot write the signature, so it ends in a timeout.

#include "cheriot_macros.h"

#define TRIGGER_ADDR  0x80200000
#define CSR_PMPCFG0   0x3a0
#define CSR_PMPADDR0  0x3b0
#define CSR_PMPADDR1  0x3b1
#define CSR_PMPADDR2  0x3b2
#define PMP_L         0x80
#define PMP_NAPOT     0x18
#define LOCKED_NONE   (PMP_L | PMP_NAPOT)
#define CAUSE_FETCH_ACCESS 1
#define CAUSE_LOAD_ACCESS  5

# x14 holds the number of the failing check.
.macro check cond, rs1, rs2
  addi x14, x14, 1
  \cond \rs1, \rs2, fail
.endm

# NAPOT pmpaddr for a 64-byte region at label
.macro napot64 rd, label
  lui \rd, %hi(\label)
  addi \rd, \rd, %lo(\label)
  srli \rd, \rd, 2
  ori \rd, \rd, 0x7
.endm

.macro la_hi rd, label
  lui \rd, %hi(\label)
  addi \rd, \rd, %lo(\label)
.endm

  .section .text.init
  .globl _start
  .option norvc

# Traps go to the boot address. x15 holds the expected mcause (0: none); the handler resumes at x8.
trap_handler:
  beqz x15, fail
  csrr x10, mcause
  bne x10, x15, fail
  li x15, 0
  csrw mepc, x8
  mret

  .org 0x80
_start:
  li x14, 0
  li x15, 0
  # Locked entries with no permissions over address 0, buf and blk
  li x6, 0x7
  csrw CSR_PMPADDR0, x6
  napot64 x6, buf
  csrw CSR_PMPADDR1, x6
  napot64 x6, blk
  csrw CSR_PMPADDR2, x6
  li x6, (LOCKED_NONE << 16) | (LOCKED_NONE << 8) | LOCKED_NONE
  csrw CSR_PMPCFG0, x6
  csrr x7, CSR_PMPCFG0
  check bne, x6, x7

  # RISC-V mode: a load from buf and a fetch from blk fault
  la_hi x9, buf
  li x15, CAUSE_LOAD_ACCESS
  la_hi x8, load_done
  lw x5, 0(x9)
load_done:
  check bne, x15, x0
  li x15, CAUSE_FETCH_ACCESS
  la_hi x8, fetch_done
  la_hi x13, blk
  jalr x1, 0(x13)
fetch_done:
  check bne, x15, x0

  # The bench raises the pin a few cycles after this write; the nops cover the pipeline.
  li x5, TRIGGER_ADDR
  sw x0, 0(x5)
  .rept 30
  nop
  .endr

  # CHERIoT mode: x9 = the memory root at buf, x13 = PCC at blk
  cspecialr x11, SCR_MTDC
  la_hi x7, buf
  csetaddr x9, x11, x7
  auipc x13, 0
  la_hi x7, blk
  csetaddr x13, x13, x7
  li x6, 0x11111111
  sw x6, 0(x9)
  lw x7, 0(x9)
  check bne, x6, x7
  li x5, 0
  jalr x1, 0(x13)
  li x6, 0x5a
  check bne, x5, x6

pass:
  cheriot_test_end TEST_PASS
fail:
  cheriot_test_end TEST_FAIL

# The code block sets x5 and returns.
  .balign 64
blk:
  li x5, 0x5a
  jalr x0, 0(x1)
  .balign 64

  .section .data
  .balign 64
buf:
  .zero 64
