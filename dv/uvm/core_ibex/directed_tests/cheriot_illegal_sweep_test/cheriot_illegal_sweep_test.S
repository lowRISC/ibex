# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# CHERIoT mode from reset: every reserved encoding class is an illegal instruction, as in
# CHERIoT-Sail: mcause 2, mtval 0 and MEPCC at the encoding. The table runs in 8-byte slots, each
# an encoding followed by `j fail`, so an encoding that executes fails. The handler checks the
# trap and resumes at the next slot. A wrongly executed encoding writes at most x5.

#include "cheriot_macros.h"

# x14 counts the slots done, so it holds the index of a failing slot; x9 points at the slot.
.set nslot, 0

.macro E32 enc
  .set nslot, nslot + 1
  .word \enc
  j fail
.endm

# A 16-bit encoding, then c.nop to keep the slot 8 bytes.
.macro E16 enc
  .set nslot, nslot + 1
  .half \enc
  .half 0x0001
  j fail
.endm

  .section .text.init
  .globl _start
  .option norvc

# Traps go to the boot address (mtcc keeps mtvec's reset value).
trap_handler:
  csrr x6, mcause
  li x7, 2
  bne x6, x7, fail
  csrr x6, mtval
  bnez x6, fail
  cspecialr x13, SCR_MEPCC
  cgetaddr x6, x13
  bne x6, x9, fail
  addi x14, x14, 1
  addi x9, x9, 8
  csetaddr x13, x13, x9
  cspecialw SCR_MEPCC, x13
  mret

  .org 0x80
_start:
  li x14, 0
  lui x9, %hi(table)
  addi x9, x9, %lo(table)
  j table

  .balign 8
table:
  # 0x5B funct7 0x7F, rs2 = 05 07 0C 0D 0E 10 16 19 1F (rd t0, cs1 ct1)
  E32 0xfe5302db
  E32 0xfe7302db
  E32 0xfec302db
  E32 0xfed302db
  E32 0xfee302db
  E32 0xff0302db
  E32 0xff6302db
  E32 0xff9302db
  E32 0xfff302db
  # 0x5B funct3 0, funct7 = 00 02 07 0E 0F 12 13 15 1D 1F 22 7E
  E32 0x007302db
  E32 0x047302db
  E32 0x0e7302db
  E32 0x1c7302db
  E32 0x1e7302db
  E32 0x247302db
  E32 0x267302db
  E32 0x2a7302db
  E32 0x3a7302db
  E32 0x3e7302db
  E32 0x447302db
  E32 0xfc7302db
  # 0x5B funct3 3-7
  E32 0x000332db
  E32 0x000342db
  E32 0x000352db
  E32 0x000362db
  E32 0x000372db
  # cspecialr ct0, scr 0 / 1 / 21 / 24 / 25 / 26 / 27 (20, 22 and 23 are the resumable NMI SCRs)
  E32 0x020002db
  E32 0x021002db
  E32 0x035002db
  E32 0x038002db
  E32 0x039002db
  E32 0x03a002db
  E32 0x03b002db
  # LOAD funct3 6, 7 (rd t0, rs1 x0)
  E32 0x00006283
  E32 0x00007283
  # STORE funct3 4-7 (rs1 x0)
  E32 0x00004023
  E32 0x00005023
  E32 0x00006023
  E32 0x00007023
  # JALR funct3 1, 2, 7
  E32 0x00001067
  E32 0x00002067
  E32 0x00007067
  # BRANCH funct3 2, 3 (offset +4)
  E32 0x00002263
  E32 0x00003263
  # MISC-MEM funct3 2 (cbo.*), 3, 4, 7
  E32 0x0000200f
  E32 0x0000300f
  E32 0x0000400f
  E32 0x0000700f
  # SYSTEM
  E32 0x000002f3  # ecall, rd = t0
  E32 0x00030073  # ecall, rs1 = t1
  E32 0x001002f3  # ebreak, rd = t0
  E32 0x30230073  # mret, rs1 = t1
  E32 0x105002f3  # wfi, rd = t0
  E32 0x00300073  # funct12 = 3
  E32 0x000042f3  # funct3 = 4
  E32 0x00200073  # uret
  E32 0x10200073  # sret
  E32 0x16000073  # sinval.vma
  E32 0x22000073  # hfence.vvma
  E32 0x62000073  # hfence.gvma
  E32 0x7b200073  # dret outside debug mode
  # opcodes with no instruction in this configuration
  E32 0x00002287  # flw t0, 0(x0)
  E32 0x00002027  # fsw
  E32 0x000022af  # amoadd.w
  E32 0x100022af  # lr.w
  E32 0x000002c3  # fmadd
  E32 0x000002c7  # fmsub
  E32 0x000002cb  # fnmsub
  E32 0x000002cf  # fnmadd
  E32 0x000002d3  # fadd
  E32 0x000072d7  # vsetvli
  E32 0x0000029b  # addiw
  E32 0x000002bb  # addw
  E32 0x0000028b  # custom-0
  E32 0x000002ab  # custom-1
  E32 0x000002df  # opcode 0x5F
  E32 0x000002eb  # opcode 0x6B
  E32 0x000002f7  # opcode 0x77
  E32 0x000002ff  # opcode 0x7F (>= 80-bit prefix)
  E32 0x000002bf  # opcode 0x3F (48-bit prefix)
  E32 0x0000029f  # opcode 0x1F (48-bit prefix)
  E32 0xffffffff
  # OP-IMM / OP
  E32 0x02031293  # slli t0, t1, 32 (shamt[5])
  E32 0x42035293  # srai t0, t1, 32
  E32 0x087362b3  # bcompress (RV32BFull only)
  E32 0x487362b3  # bdecompress (RV32BFull only)
  E32 0x047302b3  # OP funct7 0x02, funct3 0
  E32 0xf87302b3  # OP funct7 0x7C, funct3 0
  E32 0x407312b3  # OP funct7 0x20, funct3 1
  # x16-x31 (illegal since CHERIoT mode is RV32E)
  E32 0x00000813  # addi x16, x0, 0
  E32 0x00080293  # addi t0, x16, 0
  E32 0x010002b3  # add t0, x0, x16
  E32 0x00000fb7  # lui x31, 0
  E32 0x00080263  # beq x16, x0, +4
  E32 0x0040086f  # jal x16, +4
  E32 0x34002873  # csrr x16, mscratch
  E32 0x03e0085b  # cspecialr c16, mscratchc
  E32 0x0000087b  # auicgp c16, 0
  # CSRs: reads (rd t0)
  E32 0x305022f3  # mtvec
  E32 0x341022f3  # mepc
  E32 0x3a0022f3  # pmpcfg0
  E32 0x3b0022f3  # pmpaddr0
  E32 0x747022f3  # mseccfg
  E32 0x757022f3  # mseccfgh
  E32 0x180022f3  # satp
  E32 0x100022f3  # sstatus
  E32 0x302022f3  # medeleg
  E32 0x303022f3  # mideleg
  E32 0xc01022f3  # time
  E32 0xc81022f3  # timeh
  E32 0x001022f3  # fflags
  E32 0x003022f3  # fcsr
  E32 0x7b0022f3  # dcsr (debug mode only)
  E32 0x7b1022f3  # dpc
  E32 0x7b2022f3  # dscratch0
  E32 0x7b3022f3  # dscratch1
  E32 0x7a4022f3  # tinfo
  E32 0x015022f3  # seed, read-only access
  # CSRs: writes to read-only CSRs
  E32 0xf1401073  # csrw mhartid, x0
  E32 0xf1101073  # csrw mvendorid, x0
  E32 0xf1201073  # csrw marchid, x0
  E32 0xf1301073  # csrw mimpid, x0
  E32 0xf1501073  # csrw mconfigptr, x0
  E32 0xc0001073  # csrw cycle, x0
  E32 0xf14322f3  # csrrs t0, mhartid, t1
  E32 0xc000e2f3  # csrrsi t0, cycle, 1
  # 16-bit
  E16 0x0000  # all zero
  E16 0x0004  # c.addi4spn / c.cincaddr4cspn, 0
  E16 0x2000  # c.fld
  E16 0xa000  # c.fsd
  E16 0x2282  # c.fldsp
  E16 0xa002  # c.fsdsp
  E16 0x6281  # c.lui t0, 0
  E16 0x6101  # c.addi16sp / c.cincaddr16csp, 0
  E16 0x6001  # c.lui x0, 0
  E16 0x9001  # c.srli, shamt[5]
  E16 0x9401  # c.srai, shamt[5]
  E16 0x1282  # c.slli, shamt[5]
  E16 0x9c01  # c.subw
  E16 0x9c21  # c.addw
  E16 0x9c71  # c.zext.w
  E16 0x9c79  # Q1 reserved
  E16 0x9c7d  # Q1 reserved
  E16 0x8c40  # Q0 funct3 100 reserved
  E16 0x9000  # Q0 funct3 100 reserved
  E16 0x4002  # c.lwsp x0
  E16 0x6002  # c.clcsp c0
  E16 0x8002  # c.jr x0 / c.cjr c0
  E16 0xb842  # cm.push
  E16 0xba42  # cm.pop
  E16 0xbc42  # cm.popretz
  E16 0xbe42  # cm.popret
  E16 0xac26  # cm.mvsa01
  E16 0xac66  # cm.mva01s
  E16 0x0a01  # c.addi x20, 0 (HINT form, x20)
  E16 0x8816  # c.mv x16, t0
  E16 0x4802  # c.lwsp x16
  # The CHERI-RISC-V capability control CSRs uccsr, sccsr and mccsr, which CHERIoT drops
  E32 0x8c0022f3  # csrr t0, uccsr
  E32 0x9c0022f3  # csrr t0, sccsr
  E32 0xbc0022f3  # csrr t0, mccsr
  E32 0x8c001073  # csrw uccsr, x0
  E32 0x9c001073  # csrw sccsr, x0
  E32 0xbc001073  # csrw mccsr, x0
table_end:
  li x7, nslot
  bne x14, x7, fail

pass:
  cheriot_test_end TEST_PASS
fail:
  cheriot_test_end TEST_FAIL
