# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# Machine ISA and upper status of CHERIoT Ibex in TestRIG: RV32E with M, C, B and the
# non-standard CHERIoT extension, and no User mode (CHERIoT mode keeps the core in M-mode).
#>QCVENGINE_TEST_V2.0
#>START_NO_SHRINK
.4byte 0xfff00093 # addi x1,x0,-1
#>START_ASSERT_LAST_VAL
.4byte 0x301022f3 # csrrs x5,misa,x0
#>END_ASSERT_LAST_VAL rd_wdata == 0x40801016 "configured ISA and RV32 width"
#>START_ASSERT_LAST_VAL
.4byte 0x30109373 # csrrw x6,misa,x1
#>END_ASSERT_LAST_VAL rd_wdata == 0x40801016 "write returns the original ISA"
#>START_ASSERT_LAST_VAL
.4byte 0x301023f3 # csrrs x7,misa,x0
#>END_ASSERT_LAST_VAL rd_wdata == 0x40801016 "ISA remains hardwired"
#>START_ASSERT_LAST_VAL
.4byte 0x310022f3 # csrrs x5,mstatush,x0
#>END_ASSERT_LAST_VAL rd_wdata == 0x0 "upper machine status reads as zero"
#>START_ASSERT_LAST_VAL
.4byte 0x31009373 # csrrw x6,mstatush,x1
#>END_ASSERT_LAST_VAL rd_wdata == 0x0 "upper machine status ignores writes"
#>START_ASSERT_LAST_VAL
.4byte 0x310023f3 # csrrs x7,mstatush,x0
#>END_ASSERT_LAST_VAL rd_wdata == 0x0 "upper machine status remains zero"
#>START_ASSERT_LAST_VAL
.4byte 0x00100293 # addi x5,x0,1
#>END_ASSERT_LAST_VAL pc_rdata == 0x8000009c "all six CSR operations retired without a trap"
#>END_NO_SHRINK
