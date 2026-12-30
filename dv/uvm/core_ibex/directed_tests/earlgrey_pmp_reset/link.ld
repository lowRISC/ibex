/* Copyright lowRISC contributors.
 * Licensed under the Apache License, Version 2.0, see LICENSE for details.
 * SPDX-License-Identifier: Apache-2.0
 *
 * Limit the linked image to the 4 KiB DV ROM window in region 13.
 */
OUTPUT_ARCH( "riscv" )
ENTRY(_start)

MEMORY
{
  dv_rom (rwx) : ORIGIN = 0x00010000, LENGTH = 0x1000
}

SECTIONS
{
  .text.init : { *(.text.init) } > dv_rom
  .text      : { *(.text) }      > dv_rom
  .data      : { *(.data) }      > dv_rom
  .bss       : { *(.bss) }       > dv_rom
}
