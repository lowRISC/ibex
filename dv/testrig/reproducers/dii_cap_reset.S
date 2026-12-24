# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# Check the reset tags, derive a tagged register from PCC, then clear it with an integer write.
#>QCVENGINE_TEST_V2.0
#>START_ASSERT_LAST_VAL
.4byte 0xfe4082db # cgettag t0, c1  -> 0
#>END_ASSERT_LAST_VAL rd_wdata == 0x0 "reset c1"
#>START_ASSERT_LAST_VAL
.4byte 0xfe47835b # cgettag t1, c15 -> 0
#>END_ASSERT_LAST_VAL rd_wdata == 0x0 "reset c15"
#>START_ASSERT_LAST_VAL
.4byte 0xfe4003db # cgettag t2, c0  -> 0
#>END_ASSERT_LAST_VAL rd_wdata == 0x0 "null c0"
.4byte 0x00000097 # auipcc c1, 0
#>START_ASSERT_LAST_VAL
.4byte 0xfe4082db # cgettag t0, c1
#>END_ASSERT_LAST_VAL rd_wdata == 0x1 "tagged PCC-derived capability"
.4byte 0x01700093 # addi ra, zero, 23
#>START_ASSERT_LAST_VAL
.4byte 0xfe40845b # cgettag s0, c1  -> 0
#>END_ASSERT_LAST_VAL rd_wdata == 0x0 "integer write clears the tag"
.4byte 0x0000017b # auicgp c2, 0: derive from the reset-null cgp
#>START_ASSERT_LAST_VAL
.4byte 0xfe4102db # cgettag t0, c2
#>END_ASSERT_LAST_VAL rd_wdata == 0x0 "reset-null cgp stays untagged"
# Test end
