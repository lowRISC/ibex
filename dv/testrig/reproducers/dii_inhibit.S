# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# Ibex mcountinhibit implements the cycle and retired-instruction inhibit bits.
#>QCVENGINE_TEST_V2.0
.4byte 0x3200d673 # csrrwi a2,mcountinhibit,1
#>START_ASSERT_LAST_VAL
.4byte 0x32002673 # csrr a2,mcountinhibit
#>END_ASSERT_LAST_VAL rd_wdata == 0x1 "CY inhibit is writable"
.4byte 0x32025073 # csrwi mcountinhibit,4
.4byte 0xb0201073 # csrw minstret,zero
.4byte 0x00000013 # nop
#>START_ASSERT_LAST_VAL
.4byte 0xb0202573 # csrr a0,minstret
#>END_ASSERT_LAST_VAL rd_wdata == 0x0 "retirement counter is inhibited"
.4byte 0x32005073 # csrwi mcountinhibit,0
.4byte 0x00000013 # nop
#>START_ASSERT_LAST_VAL
.4byte 0xb0202573 # csrr a0,minstret
#>END_ASSERT_LAST_VAL rd_wdata == 0x2 "clearing IR and the following NOP both retire"
# Test end
