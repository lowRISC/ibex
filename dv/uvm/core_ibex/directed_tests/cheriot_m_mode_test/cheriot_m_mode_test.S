# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# CHERIoT mode has no U-mode: misa.U reads 0, MPP and MNPP read as M and stay M when written,
# MPRV reads 0 and stays 0 when written, and mret and mnret return to M. A CSR read after each
# return would trap in U-mode.

#include "cheriot_macros.h"

#define MISA_U (1 << 20)
#define MSTATUS_MPP 0x1800
#define MSTATUS_MPRV (1 << 17)

  .option norvc
  .section .text.init
  .globl _start

# Traps go to the boot address (mtcc keeps mtvec's reset value); no trap is expected.
trap_handler:
  j fail

# Fails unless the bits \mask of \csr are all set.
.macro check_set csr, mask
  csrr x5, \csr
  li   x6, \mask
  and  x5, x5, x6
  bne  x5, x6, fail
.endm

# Points \scr at \label, the return address of the next mret or mnret.
.macro set_return scr, label
  la   x5, \label
  csetaddr x5, x9, x5
  cspecialw \scr, x5
.endm

  .org 0x80
_start:
  # Code root: auipc is auipcc in CHERIoT mode
  auipc x9, 0

  # misa.U reads 0
  csrr x5, misa
  li   x6, MISA_U
  and  x5, x5, x6
  bne  x5, x0, fail

  # MPP and MNPP read as M from reset and keep M when software writes U
  check_set mstatus, MSTATUS_MPP
  li   x6, MSTATUS_MPP
  csrc mstatus, x6
  check_set mstatus, MSTATUS_MPP
  check_set CSR_MNSTATUS, MNSTATUS_MNPP
  li   x6, MNSTATUS_MNPP
  csrc CSR_MNSTATUS, x6
  check_set CSR_MNSTATUS, MNSTATUS_MNPP

  # MPRV is read-only zero
  li   x6, MSTATUS_MPRV
  csrs mstatus, x6
  csrr x5, mstatus
  and  x5, x5, x6
  bne  x5, x0, fail

  # Two mrets in a row: the first one sets MPP, which the second one uses
  set_return SCR_MEPCC, after_mret_1
  mret
  j    fail
after_mret_1:
  check_set mstatus, MSTATUS_MPP
  set_return SCR_MEPCC, after_mret_2
  mret
  j    fail
after_mret_2:
  check_set mstatus, MSTATUS_MPP

  # mnret
  set_return SCR_MNEPCC, after_mnret
  MNRET
  j    fail
after_mnret:
  check_set CSR_MNSTATUS, MNSTATUS_MNPP

pass:
  cheriot_test_end TEST_PASS
fail:
  cheriot_test_end TEST_FAIL
