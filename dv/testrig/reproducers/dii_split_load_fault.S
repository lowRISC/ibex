# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# A misaligned word load spans the two unmapped words at addresses 0 and 4.
#>QCVENGINE_TEST_V2.0
.4byte 0x00102303 # lw t1, 1(zero)
#>START_ASSERT_LAST_VAL
.4byte 0x342023f3 # csrr t2, mcause
#>END_ASSERT_LAST_VAL rd_wdata == 5 "unmapped load reports a load access fault"
