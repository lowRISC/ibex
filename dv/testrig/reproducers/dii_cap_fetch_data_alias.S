# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# CHERIoT DII replay. The instruction executing at boot PC + 24 reads a word
# previously stored there. Jump back and inject a compressed instruction at
# the same PC. The load must return 85 and the compressed add must produce 86.
# Every register but PCC starts untagged (dii_cap_reset), so the store and load
# use an authority derived from the memory root that MTDC holds at reset.
#>QCVENGINE_TEST_V2.0
.4byte 0x00000297 # auipc t0, 0
.4byte 0x03d0035b # cspecialr c6, mtdc (the memory root)
.4byte 0x205302db # csetaddr c5, c6, x5 (the root at the boot PC)
.4byte 0x05500313 # addi t1, zero, 85
#>START_ASSERT_LAST_VAL
.4byte 0x0062ac23 # sw t1, 24(c5)
#>END_ASSERT_LAST_VAL trap == 0 "store to the fetch PC"
.4byte 0x00000001 # c.nop
.4byte 0x00000001 # c.nop
#>START_ASSERT_LAST_VAL
#>START_ASSERT_LAST_VAL
.4byte 0x0182a383 # lw t2, 24(c5)
#>END_ASSERT_LAST_VAL rd_wdata == 0x55 "data at the fetch PC"
#>END_ASSERT_LAST_VAL pc_rdata == 0x80000098 "load at the fetch PC"
.4byte 0xffdff06f # jal zero, -4
#>START_ASSERT_LAST_VAL
#>START_ASSERT_LAST_VAL
.4byte 0x00000385 # c.addi t2, 1
#>END_ASSERT_LAST_VAL rd_wdata == 0x56 "replacement compressed instruction"
#>END_ASSERT_LAST_VAL pc_rdata == 0x80000098 "replacement at the same PC"
# Test end
