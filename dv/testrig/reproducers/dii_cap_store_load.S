# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# CHERIoT DII stream for the controls: register writes, a store, one load and a capability store.
# The bench corrupts a response, a field or a signal, so the stream itself asserts nothing. The
# accesses use an authority derived from the memory root that MTDC holds at reset.
#>QCVENGINE_TEST_V2.0
.4byte 0x00000297 # auipc t0, 0
.4byte 0x03d0035b # cspecialr c6, mtdc (the memory root)
.4byte 0x205302db # csetaddr c5, c6, x5
.4byte 0x05500313 # addi t1, zero, 85
.4byte 0x0462a023 # sw t1, 64(c5)
.4byte 0x0402a383 # lw t2, 64(c5)
.4byte 0x0252b823 # csc c5, 48(c5)
.4byte 0x00000013 # nop
# Test end
