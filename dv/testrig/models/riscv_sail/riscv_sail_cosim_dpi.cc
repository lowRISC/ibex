// Copyright lowRISC contributors.
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// DPI bridge between the RISC-V (non-CHERI) Sail model, generated in RVFI-DII
// mode, and its two users: the ibex_dii_agent (TestRIG) scoreboard and the UVM
// cosim scoreboard's RISC-V Sail checker. Same shape as
// cheriot_sail/cheriot_sail_cosim_dpi.cc without the capability state. Built
// with hidden visibility so its Sail symbols cannot clash with the CHERIoT
// model's when both libraries are linked into one simulation.
//
// The model is configured to Ibex's architectural choices (the ones the ISA
// leaves to the implementation), never from DUT state: see
// riscv_sail_cosim_init().

// clang-format off
// The generated Sail headers require this include order.
#include "riscv_sail_cosim_dpi.h"

#include <csetjmp>
#include <cstdio>
#include <string>
#include <vector>

#include <gmp.h>

extern "C" {
#include "sail.h"
#include "sail_failure.h"
#include "riscv_rvfi_model_RV32.h"
#include "ibex_platform_csrs.h"
// clang-format on

void model_init(void);
void model_fini(void);

// Referenced by riscv_platform*.c but defined in riscv_sim.c, which is not
// linked.
bool config_print_instr = false;
bool config_print_reg = false;
bool config_print_mem_access = false;
bool config_print_platform = false;
bool config_print_exception = false;
FILE *trace_log = nullptr;

extern uint64_t rv_ram_base;
extern uint64_t rv_ram_size;
extern uint64_t rv_rom_base;
extern uint64_t rv_rom_size;
extern uint64_t rv_clint_base;
extern uint64_t rv_clint_size;
extern uint64_t rv_htif_tohost;
extern uint64_t rv_pmp_count;
extern uint64_t rv_pmp_grain;
extern bool rv_enable_fdext;
extern bool rv_enable_zfinx;
extern bool rv_enable_vext;
extern bool rv_enable_misaligned;
extern bool rv_enable_writable_misa;
extern bool rv_mtval_has_illegal_inst_bits;
// Sail register marchid (generated C): the model's init leaves it 0.
extern uint64_t zmarchid;

// Sail runtime (rts.c): store one byte into the model's sparse memory.
void write_mem(uint64_t addr, uint64_t byte_val);
}  // extern "C"

static bool s_initialized = false;
static int64_t s_step_no = 0;
// The DUT's pending interrupts (set_mip), applied at each step.
static std::vector<std::string> s_errors;

// Applied by the next init. The defaults are the TestRIG bench's
// (core_ibex_testrig_tb_top.sv): 8 MiB RAM at 0x80000000 and no PMP. The UVM
// cosim calls riscv_sail_cosim_configure() first.
static uint64_t s_ram_base = UINT64_C(0x80000000);
static uint64_t s_ram_size = UINT64_C(0x800000);
static uint64_t s_pmp_count = 0;
static uint64_t s_pmp_grain = 0;

void riscv_sail_cosim_configure(const svBitVecVal *ram_base_p,
                                const svBitVecVal *ram_size_p, int pmp_count,
                                int pmp_grain) {
  s_ram_base = (uint64_t)ram_base_p[0];
  s_ram_size = (uint64_t)ram_size_p[0];
  s_pmp_count = (uint64_t)pmp_count;
  s_pmp_grain = (uint64_t)pmp_grain;
}

// misa.B, applied by the next init: set when the core is configured with
// bit-manipulation (RV32B != RV32BNone; ibex/doc/01_overview/compliance.rst
// lists B as configurable). Default off.
static bool s_misa_b = false;

void riscv_sail_cosim_set_misa_b(svBit b) { s_misa_b = b != 0; }

static uint64_t lbits_low64(lbits *v) { return (uint64_t)mpz_get_ui(*v->bits); }

void riscv_sail_cosim_init(const svBitVecVal *boot_addr_p) {
  uint32_t boot_addr = boot_addr_p[0];
  if (s_initialized) {
    model_fini();
  }
  rv_enable_fdext = false;
  rv_enable_zfinx = false;
  // ibex performs misaligned loads/stores in hardware (split into two bus
  // accesses); the model must not trap on them. The sail-riscv platform default
  // is false.
  rv_enable_misaligned = true;
  // Further implementation choices, all Ibex's (the sail-riscv platform
  // defaults differ):
  // - no V extension;
  // - misa is read-only (WARL, ibex_cs_registers.sv CSR_MISA write is ignored);
  // - on an illegal instruction mtval holds the instruction word
  // (ibex_controller.sv);
  // - PMP regions and granularity are configuration parameters (PMPNumRegions,
  // PMPGranularity).
  rv_enable_vext = false;
  rv_enable_writable_misa = false;
  rv_mtval_has_illegal_inst_bits = true;
  rv_pmp_count = s_pmp_count;
  rv_pmp_grain = s_pmp_grain;
  model_init();
  zinit_model(UNIT);
  // Match ibex_cs_registers.sv MSTATUS_RST_VAL (mpie=1, mpp=U): MPIE=bit 7,
  // MPP=[12:11]. mpp=U is legal here: standard RISC-V mode has U-mode
  // (misa.U=1), unlike CHERIoT mode.
  zmstatus.zbits = (zmstatus.zbits & ~UINT64_C(0x1800)) | UINT64_C(0x80);
  zmisa.zbits &= ~((UINT64_C(1) << 18) | (UINT64_C(1) << 0));
  zmisa.zbits = s_misa_b ? (zmisa.zbits | (UINT64_C(1) << 1))
                         : (zmisa.zbits & ~(UINT64_C(1) << 1));
  zext_rvfi_init(UNIT);
  zmarchid = UINT64_C(0x16);

  // RAM as configured (TestRIG default: 8 MiB at 0x80000000, as the CHERIoT
  // model and core_ibex_testrig_tb_top.sv). No ROM, no HTIF, and no CLINT: ibex
  // has no core-local timer (its timer interrupt is a pin), so the CLINT range
  // must be plain memory, as on the DUT's bus.
  rv_ram_base = s_ram_base;
  rv_ram_size = s_ram_size;
  rv_rom_base = UINT64_C(0);
  rv_rom_size = UINT64_C(0);
  rv_clint_base = UINT64_C(0);
  rv_clint_size = UINT64_C(0);
  rv_htif_tohost = UINT64_C(0);

  // Ibex's reset PC is {boot_addr[31:8], 8'h80} (ibex_if_stage.sv PC_BOOT).
  zPC = (uint64_t)((boot_addr & ~0xffu) | 0x80u);
  // Ibex's reset mtvec is {boot_addr[31:8], 6'b0, 2'b01}: vectored mode, the
  // only mode it implements (ibex_cs_registers.sv). Exceptions go to the base
  // in either mode, which is why TestRIG (no interrupts) never saw the old
  // direct-mode value; interrupts do not.
  zmtvec.zbits = (uint64_t)((boot_addr & ~0xffu) | 0x1u);

  s_step_no = 0;
  s_errors.clear();
  have_exception = false;
  s_initialized = true;
}

int riscv_sail_cosim_step(const svBitVecVal *insn_p, const svBitVecVal *pc_p) {
  uint32_t insn = insn_p[0];
  uint32_t pc = pc_p[0];

  if (!s_initialized) {
    s_errors.emplace_back("riscv-sail step before init");
    return -1;
  }

  // RVFI-DII instruction packet: insn[31:0], time[47:32], cmd[55:48] (1 =
  // execute).
  uint64_t pkt = (uint64_t)insn | ((uint64_t)(s_step_no & 0xffff) << 32) |
                 ((uint64_t)0x01 << 48);
  zrvfi_set_instr_packet(pkt);
  zrvfi_zzero_exec_packet(UNIT);

  // The model runs on its own PC and is not resynced to the RTL: divergence is
  // the scoreboard's to report (next-pc / trap-target checks), not the bridge's
  // to hide.
  (void)pc;

  sail_int sail_step;
  CREATE(sail_int)(&sail_step);
  CONVERT_OF(sail_int, mach_int)(&sail_step, s_step_no);

  // sail_match_failure()/sail_assert() longjmp back here instead of exiting the
  // simulator.
  sail_recovery_buf_active = 1;
  if (setjmp(sail_recovery_buf) != 0) {
    sail_recovery_buf_active = 0;
    KILL(sail_int)(&sail_step);
    char buf[400];
    snprintf(buf, sizeof(buf),
             "riscv-sail could not step insn=0x%08x pc=0x%08x (Sail %s)", insn,
             pc, sail_recovery_msg);
    s_errors.emplace_back(buf);
    s_step_no++;
    return -1;
  }
  // zstep() returns false when a trap was taken before any instruction ran (a
  // fetch fault or an interrupt); riscv_sim.c's RVFI-DII loop still sends that
  // trace, so it is compared like any other step, not treated as a failure.
  uint64_t fault_addr = 0;
  (void)ibex_take_access_fault_addr(&fault_addr);
  (void)zstep(sail_step);
  sail_recovery_buf_active = 0;
  KILL(sail_int)(&sail_step);
  s_step_no++;
  // The second part of a word-crossing access faulted (the model's PMP check,
  // split as Ibex splits it): mtval is that part's address, not the access's
  // (cs_registers.rst mtval; UVM riscv_pmp_full_random_test: csrr mtval rtl
  // 0x3a9c0000, model 0x3a9bfffe).
  if (ibex_take_access_fault_addr(&fault_addr) &&
      z_get_RVFI_DII_Execution_Packet_InstMetaData_rvfi_trap(zrvfi_inst_data) !=
          0) {
    zmtval = fault_addr;
  }

  // A Sail `throw` leaves have_exception set, and every later zstep() would
  // return at once; riscv_sim.c stops here. Report it and clear it.
  if (have_exception) {
    have_exception = false;
    s_errors.emplace_back("riscv-sail model raised a Sail exception at step " +
                          std::to_string(s_step_no - 1));
    return -1;
  }
  return 0;
}

void riscv_sail_cosim_set_mcycle(uint64_t mcycle) { zmcycle = mcycle; }

uint32_t riscv_sail_cosim_get_pc(void) { return (uint32_t)zPC; }

void riscv_sail_cosim_set_pc(const svBitVecVal *pc_p) {
  zPC = (uint64_t)pc_p[0];
}

void riscv_sail_cosim_set_mhpmcounter(uint32_t idx, uint64_t value) {
  ibex_platform_set_mhpmcounter(idx, value);
}

void riscv_sail_cosim_set_ic_scr_key_valid(svBit valid) {
  ibex_platform_set_ic_scr_key_valid(valid != 0);
}

// The build's MHPMCounterNum (see cheriot_sail_cosim_set_mhpm_counter_num). Set
// before init.
void riscv_sail_cosim_set_mhpm_counter_num(uint32_t num) {
  ibex_platform_set_mhpm_counter_num(num);
}

// The DUT entered an interrupt handler. The model cannot see the IRQ pins, so
// it is given the pending bits (mip) and nothing else: whether the interrupt is
// enabled, which one wins, and where it goes come from the model's own
// privilege level, mstatus, mie and mtvec.
int riscv_sail_cosim_take_interrupt(const svBitVecVal *mip_p) {
  if (!s_initialized) {
    s_errors.emplace_back("riscv-sail take_interrupt before init");
    return -1;
  }
  // Ibex's fast interrupts (mip/mie 30:16, irq_fast_i): "they take priority
  // over all other interrupts and between fast interrupts the highest priority
  // is given to the interrupt with the lowest ID" (exception_interrupts.rst).
  // The model's dispatch knows only the standard ones, so a fast one is entered
  // here as the privileged spec's trap entry, from the model's state: mepc the
  // model's PC, mcause 0x80000000 | ID, mtval 0, MPIE := MIE, MIE := 0, MPP :=
  // the privilege, M-mode, PC := mtvec base + 4 * ID (Ibex's mtvec is always
  // vectored).
  {
    const bool mie_set = (zmstatus.zbits >> 3) & 1;
    const bool can_take = zcur_privilege != zMachine || mie_set;
    const uint64_t fast =
        (uint64_t)mip_p[0] & zmie.zbits & UINT64_C(0x7FFF0000);
    if (can_take && fast != 0) {
      const unsigned id = (unsigned)__builtin_ctzll(fast);
      const uint64_t mpp =
          zcur_privilege == zMachine ? 3 : (zcur_privilege == zUser ? 0 : 1);
      uint64_t ms = zmstatus.zbits & ~UINT64_C(0x1888);
      ms |= (uint64_t)mie_set << 7 | mpp << 11;
      zmstatus.zbits = ms;
      zmepc = zPC;
      zmcause.zbits = UINT64_C(0x80000000) | id;
      zmtval = 0;
      zcur_privilege = zMachine;
      zPC = (zmtvec.zbits & ~UINT64_C(3)) + 4 * (uint64_t)id;
      return 0;
    }
  }

  const uint64_t saved_mip = zmip.zbits;
  zmip.zbits = (uint64_t)mip_p[0];

  zrvfi_zzero_exec_packet(UNIT);
  sail_int sail_step;
  CREATE(sail_int)(&sail_step);
  CONVERT_OF(sail_int, mach_int)(&sail_step, s_step_no);
  sail_recovery_buf_active = 1;
  if (setjmp(sail_recovery_buf) != 0) {
    sail_recovery_buf_active = 0;
    KILL(sail_int)(&sail_step);
    zmip.zbits = saved_mip;
    s_errors.emplace_back(
        std::string("riscv-sail could not take the interrupt (Sail ") +
        sail_recovery_msg + ")");
    return -1;
  }
  const bool stepped = zstep(sail_step);
  sail_recovery_buf_active = 0;
  KILL(sail_int)(&sail_step);
  // mip is an input: restore it so the pending bits are not left latched in the
  // model.
  zmip.zbits = saved_mip;

  if (have_exception) {
    have_exception = false;
    s_errors.emplace_back(
        "riscv-sail model raised a Sail exception taking an interrupt");
    return -1;
  }
  if (stepped) {
    char buf[200];
    snprintf(buf, sizeof(buf),
             "DUT took an interrupt the model did not: model executed an "
             "instruction instead "
             "(mip=0x%08x mie=0x%08llx mstatus=0x%08llx)",
             mip_p[0], (unsigned long long)zmie.zbits,
             (unsigned long long)zmstatus.zbits);
    s_errors.emplace_back(buf);
    return -1;
  }
  return 0;
}

// Mirrors the model's own decision (dispatchInterrupt; ibex has no S-mode, so
// no delegation): an interrupt is taken when one of the pending bits is enabled
// in mie, and the hart runs below M-mode or has mstatus.MIE set. Reads the
// model's state only.
int riscv_sail_cosim_irq_would_take(const svBitVecVal *mip_p) {
  if (!s_initialized) {
    return 0;
  }
  const uint64_t enabled = (uint64_t)mip_p[0] & zmie.zbits;
  const bool mie_set = (zmstatus.zbits >> 3) & 1;
  return enabled != 0 && (zcur_privilege != zMachine || mie_set);
}

uint32_t riscv_sail_cosim_get_pc_wdata(void) {
  return (uint32_t)z_get_RVFI_DII_Execution_Packet_PC_rvfi_pc_wdata(
      zrvfi_pc_data);
}

svBit riscv_sail_cosim_get_trap(void) {
  return z_get_RVFI_DII_Execution_Packet_InstMetaData_rvfi_trap(
             zrvfi_inst_data) != 0;
}

// The privilege the model is at now, in the RISC-V encoding of rvfi_mode (0 U,
// 1 S, 3 M). Read before a step, it is the privilege the next instruction
// executes at.
uint32_t riscv_sail_cosim_get_priv(void) {
  switch (zcur_privilege) {
    case zUser:
      return 0;
    case zSupervisor:
      return 1;
    default:
      return 3;
  }
}

uint32_t riscv_sail_cosim_get_rd_addr(void) {
  if (!zrvfi_int_data_present)
    return 0;
  return (uint32_t)z_get_RVFI_DII_Execution_Packet_Ext_Integer_rvfi_rd_addr(
      zrvfi_int_data);
}

uint32_t riscv_sail_cosim_get_rd_wdata(void) {
  if (!zrvfi_int_data_present)
    return 0;
  return (uint32_t)z_get_RVFI_DII_Execution_Packet_Ext_Integer_rvfi_rd_wdata(
      zrvfi_int_data);
}

uint32_t riscv_sail_cosim_get_mem_addr(void) {
  if (!zrvfi_mem_data_present)
    return 0;
  return (uint32_t)z_get_RVFI_DII_Execution_Packet_Ext_MemAccess_rvfi_mem_addr(
      zrvfi_mem_data);
}

uint32_t riscv_sail_cosim_get_mem_rmask(void) {
  if (!zrvfi_mem_data_present)
    return 0;
  return (uint32_t)z_get_RVFI_DII_Execution_Packet_Ext_MemAccess_rvfi_mem_rmask(
      zrvfi_mem_data);
}

uint32_t riscv_sail_cosim_get_mem_wmask(void) {
  if (!zrvfi_mem_data_present)
    return 0;
  return (uint32_t)z_get_RVFI_DII_Execution_Packet_Ext_MemAccess_rvfi_mem_wmask(
      zrvfi_mem_data);
}

uint64_t riscv_sail_cosim_get_mem_rdata(void) {
  if (!zrvfi_mem_data_present)
    return 0;
  lbits v;
  CREATE(lbits)(&v);
  z_get_RVFI_DII_Execution_Packet_Ext_MemAccess_rvfi_mem_rdata(&v,
                                                               zrvfi_mem_data);
  uint64_t r = lbits_low64(&v);
  KILL(lbits)(&v);
  return r;
}

uint64_t riscv_sail_cosim_get_mem_wdata(void) {
  if (!zrvfi_mem_data_present)
    return 0;
  lbits v;
  CREATE(lbits)(&v);
  z_get_RVFI_DII_Execution_Packet_Ext_MemAccess_rvfi_mem_wdata(&v,
                                                               zrvfi_mem_data);
  uint64_t r = lbits_low64(&v);
  KILL(lbits)(&v);
  return r;
}

int riscv_sail_cosim_get_num_errors(void) { return (int)s_errors.size(); }

const char *riscv_sail_cosim_get_error(int index) {
  if (index < 0 || (size_t)index >= s_errors.size())
    return "";
  return s_errors[(size_t)index].c_str();
}

void riscv_sail_cosim_clear_errors(void) { s_errors.clear(); }
