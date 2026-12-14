# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# Hand-written TestRIG reproducer (QuickCheckVEngine trace format), riscv flavour:
#
# Companion to zcmp_push_first_op_trap.S: Zcmp instructions that do not trap. Before the DII hook
# acked a Zcmp packet when ID took its first micro-op (DII_SIM block in rtl/ibex_icache.sv), the
# packet was acked only with the last micro-op, so the first ones retired as "never injected", and
# the driver, counting retirements per micro-op, offered the next word while the decoder was still
# expanding this one.
#
# Expected: every instruction retires and is compared, no mismatch; cm.pop restores s0 = 0x55 and
# ra = 0x66 after they were cleared, and cm.mva01s copies s0/s1 into a0/a1.
#>QCVENGINE_TEST_V2.0
.4byte 0x80001137 # lui   sp, 0x80001        (inside the 8 MiB data memory at 0x8000_0000)
.4byte 0x05500413 # addi  s0, zero, 0x55
.4byte 0x06600093 # addi  ra, zero, 0x66
.4byte 0x07700493 # addi  s1, zero, 0x77
.4byte 0x0000b852 # cm.push {ra, s0}, -16    (3 micro-ops: sw s0, sw ra, addi sp)
.4byte 0x00000413 # addi  s0, zero, 0
.4byte 0x00000093 # addi  ra, zero, 0
.4byte 0x0000ba52 # cm.pop  {ra, s0}, 16     (3 micro-ops: lw s0, lw ra, addi sp)
.4byte 0x0000ac66 # cm.mva01s s0, s1         (2 micro-ops: mv a0, s0; mv a1, s1)
.4byte 0x00000013 # nop
# Test end
