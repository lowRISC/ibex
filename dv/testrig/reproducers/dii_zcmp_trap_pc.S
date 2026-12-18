# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# The handler starts at mtvec after ECALL. Both register moves share one PC.
#>QCVENGINE_TEST_V2.0
.4byte 0x01700993 # li s3,23
.4byte 0x00000073 # ecall
.2byte 0xadee     # cm.mva01s s3,s3
#>START_ASSERT_LAST_VAL
.4byte 0x00b50533 # add a0,a0,a1
#>END_ASSERT_LAST_VAL rd_wdata == 0x2e "both moves retire before addition"
# Test end
