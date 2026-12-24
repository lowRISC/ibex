// Copyright lowRISC contributors.
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// DPI imports for the cheriot-sail cosim oracle.
// Include this file in any SV module that calls into the Sail model.

`ifndef CHERIOT_SAIL_COSIM_DPI_SVH
`define CHERIOT_SAIL_COSIM_DPI_SVH

// Initialize (or re-initialize after reset) the Sail model.
// boot_addr: reset PC and mtvec (match CHERIoT-Ibex boot_addr_i).
import "DPI-C" function void cheriot_sail_cosim_init(bit [31:0] boot_addr);

// Advance the model by one retired CHERIoT instruction and compare outputs.
//
// insn:          32-bit instruction word (RVFI rvfi_insn)
// pc:            instruction PC (rvfi_pc_rdata)
// cheri_rf_we:   1 if instruction wrote a capability register
// cheri_rd:      5-bit destination capability register address
// cheri_rtag:    tag bit written to the capability register by the RTL
// rtl_rd_wdata:  32-bit integer register write data (rvfi_rd_wdata)
// rtl_trap:      1 if the RTL took a trap this instruction
//
// Returns 0 on match, -1 on mismatch (errors queued in the model).
import "DPI-C" function int cheriot_sail_cosim_step(
  bit [31:0] insn,
  bit [31:0] pc,
  bit        cheri_rf_we,
  bit [ 4:0] cheri_rd,
  bit        cheri_rtag,
  bit [31:0] rtl_rd_wdata,
  bit        rtl_trap
);

// The DUT entered an interrupt handler: give the model the DUT's pending bits and let it take
// the interrupt from its own state. Call before stepping the handler's first instruction.
import "DPI-C" function int cheriot_sail_cosim_take_interrupt(bit [31:0] mip);

// 1 if the model would take an interrupt were these bits pending (mie and mstatus.MIE). Changes
// nothing.
import "DPI-C" function int cheriot_sail_cosim_irq_would_take(bit [31:0] mip);

// Error reporting.
import "DPI-C" function int  cheriot_sail_cosim_get_num_errors();
import "DPI-C" function string cheriot_sail_cosim_get_error(int index);
import "DPI-C" function void cheriot_sail_cosim_clear_errors();

// Push the RTL's mcycle counter into the Sail model before each step so that
// csrr mcycle instructions return the hardware value.  The Sail DII model
// does not advance mcycle on its own; without this push both csrr reads
// would return 0 and arithmetic on those values would mismatch the RTL.
import "DPI-C" function void cheriot_sail_cosim_set_mcycle(longint unsigned mcycle);

import "DPI-C" function void cheriot_sail_cosim_set_mhpmcounter(int unsigned idx,
                                                               longint unsigned value);
import "DPI-C" function void cheriot_sail_cosim_set_ic_scr_key_valid(bit valid);
// set_mhpm_counter_num: MHPMCounterNum of the build (configuration: call before init)
import "DPI-C" function void cheriot_sail_cosim_set_mhpm_counter_num(int unsigned num);

// Fields of the RVFI execution packet produced by the last step(). The rd and
// mem getters return 0 when the model reported no integer write / memory access.
import "DPI-C" function int unsigned     cheriot_sail_cosim_get_pc_wdata();
import "DPI-C" function bit              cheriot_sail_cosim_get_trap();
import "DPI-C" function int unsigned cheriot_sail_cosim_get_priv();
import "DPI-C" function int unsigned     cheriot_sail_cosim_get_rd_addr();
import "DPI-C" function int unsigned     cheriot_sail_cosim_get_rd_wdata();
import "DPI-C" function int unsigned     cheriot_sail_cosim_get_cd_addr();
import "DPI-C" function longint unsigned cheriot_sail_cosim_get_cd_wdata();
import "DPI-C" function bit              cheriot_sail_cosim_get_cd_wtag();
import "DPI-C" function int unsigned     cheriot_sail_cosim_get_mem_addr();
import "DPI-C" function int unsigned     cheriot_sail_cosim_get_mem_rmask();
import "DPI-C" function int unsigned     cheriot_sail_cosim_get_mem_wmask();
import "DPI-C" function longint unsigned cheriot_sail_cosim_get_mem_rdata();
import "DPI-C" function longint unsigned cheriot_sail_cosim_get_mem_wdata();
import "DPI-C" function bit              cheriot_sail_cosim_get_mem_wtag();

`endif  // CHERIOT_SAIL_COSIM_DPI_SVH
