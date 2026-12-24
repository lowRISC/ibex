# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# Enable MIE with timer and external requests pending. Read the selected cause in the handler.
#>QCVENGINE_TEST_V2.0
.4byte 0x30047073 # csrci mstatus, 8
.4byte 0x88000293 # li t0, -1920 (both MTIE and MEIE set)
.4byte 0x3042a073 # csrs mie, t0
#>INTERRUPT_REQUEST 7
#>INTERRUPT_REQUEST 11
.4byte 0x30046073 # csrsi mstatus, 8
#>INTERRUPT_BARRIER
#>START_ASSERT_LAST_VAL
.4byte 0x34202373 # csrr t1, mcause
#>END_ASSERT_LAST_VAL rd_wdata == 0x8000000b "external interrupt has priority"
