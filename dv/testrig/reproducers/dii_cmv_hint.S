# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# C.MV with rd=x0 and a nonzero implemented source is a two-byte hint.
#>QCVENGINE_TEST_V2.0
#>START_NO_SHRINK
.4byte 0x00700193 # addi x3,x0,7
.2byte 0x800e     # c.mv x0,x3
#>START_ASSERT_LAST_VAL
.4byte 0x00118193 # addi x3,x3,1
#>END_ASSERT_LAST_VAL rd_wdata == 0x8 "source register survives the hint"
.2byte 0x803e     # c.mv x0,x15
#>START_ASSERT_LAST_VAL
.4byte 0x00100293 # addi x5,x0,1
#>END_ASSERT_LAST_VAL pc_rdata == 0x8000008c "both two-byte hints retired in sequence"
#>END_NO_SHRINK
