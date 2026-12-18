# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# A pending machine timer must survive the instruction that enables interrupts.
# The handler reads mcause after the barrier clears the input line.
#>QCVENGINE_TEST_V2.0
.4byte 0x30047073 # csrci mstatus, 8
.4byte 0x08000293 # li t0, 128
.4byte 0x3042a073 # csrs mie, t0
#>INTERRUPT_REQUEST 7
.4byte 0x30046073 # csrsi mstatus, 8
#>INTERRUPT_BARRIER
#>START_ASSERT_LAST_VAL
.4byte 0x34202373 # csrr t1, mcause
#>END_ASSERT_LAST_VAL rd_wdata == 0x80000007 "machine timer on MIE enable"
