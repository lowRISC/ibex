# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# RISC-V DII stream for the controls: register writes, a store and one load. The bench corrupts
# a response, a field or a signal, so the stream itself asserts nothing.
#>QCVENGINE_TEST_V2.0
.4byte 0x00000297 # auipc t0, 0
.4byte 0x05500313 # addi t1, zero, 85
.4byte 0x0462a023 # sw t1, 64(t0)
.4byte 0x0402a383 # lw t2, 64(t0)
.4byte 0x00000013 # nop
# Test end
