# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# Zcmp CM.MVSA01 requires two distinct destination registers.
#>QCVENGINE_TEST_V2.0
#>START_NO_SHRINK
.4byte 0x01100513 # addi a0,zero,17
.4byte 0x01d00593 # addi a1,zero,29
.2byte 0xac26     # cm.mvsa01 s0,s1
#>START_ASSERT_LAST_VAL
.4byte 0x00040293 # addi t0,s0,0
#>END_ASSERT_LAST_VAL rd_wdata == 0x11 "first destination receives a0"
#>START_ASSERT_LAST_VAL
.4byte 0x00048293 # addi t0,s1,0
#>END_ASSERT_LAST_VAL rd_wdata == 0x1d "second destination receives a1"
.2byte 0xad2a     # reserved: both destinations are s2
#>START_ASSERT_LAST_VAL
.4byte 0x342022f3 # csrr t0,mcause
#>END_ASSERT_LAST_VAL rd_wdata == 0x2 "equal destinations raise illegal instruction"
#>START_ASSERT_LAST_VAL
.4byte 0x00090293 # addi t0,s2,0
#>END_ASSERT_LAST_VAL rd_wdata == 0x0 "reserved encoding leaves s2 unchanged"
#>END_NO_SHRINK
