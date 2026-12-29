// Copyright lowRISC contributors.
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// CHERIoT definitions for directed tests, which run in CHERIoT mode and are
// written in CHERIoT assembly syntax. Capability register cN is written as xN.

#ifndef CHERIOT_MACROS_H
#define CHERIOT_MACROS_H

// Assembler macros, not C: clang-format would join their lines.
// clang-format off

#include "ibex_macros.h"

.option arch, +xcheriot

// The NMI SCRs have no assembler names
#define SCR_MNTCC      20
#define SCR_MNSCRATCHC 22
#define SCR_MNEPCC     23

// The assembler turns cgetaddr into mv, so encode CGetAddr itself
.macro cgetaddr rd, cs1;  .insn r 0x5b, 0, 0x7f, \rd, \cs1, x15;  .endm

// Ends the test with TEST_PASS or TEST_FAIL. Stores need a capability in CHERIoT mode, so the
// signature is written through one derived from mtdc. Uses x1, x2, x3 and x15.
.macro cheriot_test_end result
  li x15, (\result << 8) | TEST_RESULT
  cspecialr x2, mtdc
  li x3, SIGNATURE_ADDR
  csetaddr x2, x2, x3
  li x1, (FINISHED_IRQ << 8) | CORE_STATUS
  sw x1, 0(x2)
  sw x15, 0(x2)
1:
  j 1b
.endm

// clang-format on

#endif  // CHERIOT_MACROS_H
