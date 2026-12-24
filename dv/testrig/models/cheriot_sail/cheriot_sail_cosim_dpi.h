// Copyright lowRISC contributors.
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef CHERIOT_SAIL_COSIM_DPI_H_
#define CHERIOT_SAIL_COSIM_DPI_H_

#include <stdint.h>

// svBitVecVal = uint32_t, svBit = unsigned char (IEEE 1800 / svdpi.h).
// Defined here so this header can be used without Xcelium headers.
#ifndef SV_PACKED_DATA_NEDTYPES
#define SV_PACKED_DATA_NEDTYPES
typedef uint32_t svBitVecVal;
typedef unsigned char svBit;
#endif

#ifdef __cplusplus
extern "C" {
#endif

// Initialize the cheriot-sail model. Must be called once before any step().
// boot_addr: reset PC and mtvec (matches CHERIoT-Ibex boot_addr_i).
// bit[31:0] → const svBitVecVal * (Xcelium DPI convention for packed vectors)
void cheriot_sail_cosim_init(const svBitVecVal *boot_addr);

// Return 1 for interrupt entry before execution, 0 for an instruction or fetch
// trap, -1 on error.
int cheriot_sail_cosim_step(const svBitVecVal *insn, const svBitVecVal *mip);

// Error reporting — same pattern as riscv_cosim_get_error.
int cheriot_sail_cosim_get_num_errors(void);
const char *cheriot_sail_cosim_get_error(int index);
void cheriot_sail_cosim_clear_errors(void);

// Push the RTL's current mcycle counter into the Sail model so that csrr
// mcycle instructions in Sail return the hardware value.  Call once per
// retired instruction, before cheriot_sail_cosim_step(), mirroring how
// riscv_cosim_set_mcycle() feeds the same value into Spike.
void cheriot_sail_cosim_set_mcycle(uint64_t mcycle);

void cheriot_sail_cosim_set_mhpmcounter(uint32_t idx, uint64_t value);
void cheriot_sail_cosim_set_ic_scr_key_valid(svBit valid);
// set_mhpm_counter_num: MHPMCounterNum of the build (configuration: call before
// init)
void cheriot_sail_cosim_set_mhpm_counter_num(uint32_t num);

// Fields of the RVFI execution packet produced by the last step(). The rd and
// mem getters return 0 when the model reported no integer write / memory
// access.
uint32_t cheriot_sail_cosim_get_pc(void);
uint32_t cheriot_sail_cosim_get_pc_wdata(void);
svBit cheriot_sail_cosim_get_trap(void);
// The model's privilege now, as rvfi_mode encodes it (0 U, 1 S, 3 M).
uint32_t cheriot_sail_cosim_get_priv(void);
uint32_t cheriot_sail_cosim_get_rd_addr(void);
uint32_t cheriot_sail_cosim_get_rd_wdata(void);
uint32_t cheriot_sail_cosim_get_cd_addr(void);
uint64_t cheriot_sail_cosim_get_cd_wdata(void);
svBit cheriot_sail_cosim_get_cd_wtag(void);
uint32_t cheriot_sail_cosim_get_mem_addr(void);
uint32_t cheriot_sail_cosim_get_mem_rmask(void);
uint32_t cheriot_sail_cosim_get_mem_wmask(void);
uint64_t cheriot_sail_cosim_get_mem_rdata(void);
uint64_t cheriot_sail_cosim_get_mem_wdata(void);
// Tag of the 8-byte capability granule at the memory record's address, read
// from the model's tag memory after the step: the RVFI memory record itself
// carries no tag.
svBit cheriot_sail_cosim_get_mem_wtag(void);
svBit cheriot_sail_cosim_get_mtcc_tag(void);

#ifdef __cplusplus
}
#endif

#endif  // CHERIOT_SAIL_COSIM_DPI_H_
