# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# RISC-V DII replay. The instruction executing at boot PC + 16 reads a word
# previously stored there. Jump back and inject a compressed instruction at
# the same PC. The load must return 85 and the compressed add must produce 86.
#>QCVENGINE_TEST_V2.0
.4byte 0x00000297 # auipc t0, 0
.4byte 0x05500313 # addi t1, zero, 85
.4byte 0x0062a823 # sw t1, 16(t0)
.4byte 0x00000001 # c.nop
.4byte 0x00000001 # c.nop
#>START_ASSERT_LAST_VAL
.4byte 0x0102a383 # lw t2, 16(t0)
#>END_ASSERT_LAST_VAL rd_wdata == 0x55 "data at the fetch PC"
.4byte 0xffdff06f # jal zero, -4
#>START_ASSERT_LAST_VAL
.4byte 0x00000385 # c.addi t2, 1
#>END_ASSERT_LAST_VAL rd_wdata == 0x56 "replacement compressed instruction"
# Test end
