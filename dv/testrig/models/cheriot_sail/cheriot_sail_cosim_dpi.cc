// Copyright lowRISC contributors.
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// Step 2: DPI bridge between cheriot-sail generated C and UVM cosim scoreboard.
//
// Wraps zinit_model / zrvfi_set_instr_packet / zstep / zrvfi_get_cheri_data
// in an extern "C" interface callable from SystemVerilog via DPI.
// This is a global singleton — the Sail model uses process-wide global state.

// clang-format off
// The generated Sail headers require this include order.
#include "cheriot_sail_cosim_dpi.h"

#include <cassert>
#include <csetjmp>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
// svBitVecVal = uint32_t, svBit = unsigned char (from IEEE 1800 / svdpi.h).
// Defined here so we can compile without Xcelium headers.
typedef uint32_t      svBitVecVal;
typedef unsigned char svBit;

// Include gmp.h first in C++ context so its inline C++ stream operators are
// declared before sail.h re-requests it inside an extern "C" block (where
// extern "C++" nesting causes compiler errors on some GCC versions).
#include <gmp.h>

extern "C" {
// sail.h will try to #include <gmp.h> but include guards make it a no-op;
// the C++ operators are already registered above.
#include "sail.h"
#include "sail_failure.h"
#include "rts.h"  // read_tag_bool: the model's tag memory
#include "riscv_rvfi_model_RV32.h"
#include "ibex_platform_csrs.h"
// clang-format on

// model_init / model_fini are defined in the generated C but not declared in
// the generated header (they live in the .c only).
void model_init(void);
void model_fini(void);

// Required callbacks referenced by riscv_platform.c / riscv_platform_impl.c
// but defined in riscv_sim.c (which we exclude to avoid its main()).
bool config_print_instr = false;
bool config_print_reg = false;
bool config_print_mem_access = false;
bool config_print_platform = false;
bool config_print_exception = false;
FILE *trace_log = nullptr;

uint64_t read_mem(uint64_t addr);

// Externally-visible memory layout globals (riscv_platform_impl.c)
extern uint64_t rv_ram_base;
extern uint64_t rv_ram_size;
extern uint64_t rv_rom_base;
extern uint64_t rv_rom_size;
extern uint64_t rv_htif_tohost;
extern uint64_t rv_clint_base;
extern uint64_t rv_clint_size;
extern bool rv_enable_fdext;
extern bool rv_enable_zfinx;
extern bool rv_enable_misaligned;
extern bool rv_enable_vext;
extern bool rv_enable_writable_misa;
extern uint64_t zmarchid;
extern uint64_t zMSHWM;
extern uint64_t zMSHWMB;
}  // extern "C"

// ---------------------------------------------------------------------------
// Module state
// ---------------------------------------------------------------------------
static bool s_initialized = false;
static int64_t s_step_no = 0;
static std::vector<std::string> s_errors;

// Init and per-step trace on stderr, only with CHERIOT_SAIL_TRACE set: TestRIG
// re-initialises the model for every test, so an unconditional trace printed
// thousands of lines per run. Errors are reported through s_errors regardless.
static bool trace_enabled(void) {
  static const bool enabled = getenv("CHERIOT_SAIL_TRACE") != nullptr;
  return enabled;
}
// The model refuses to run a trap loop through an untagged PCC and MTCC
// (cheri_addr_checks.sail: not_implemented "Untagged PCC and MTCC infinite
// loops"). Architecturally every later fetch faults back to MTCC, so until the
// next reset each step is reported as a trap to MTCC.address.
static bool s_pcc_mtcc_loop = false;
// Helpers
// ---------------------------------------------------------------------------

// Retrieve the CHERI extension packet and extract the two scalar fields we
// check: capability destination register address and write-tag bit.
static void get_cheri_output(uint64_t *out_cd_addr, uint64_t *out_cd_wtag) {
  lbits raw;
  CREATE(lbits)(&raw);
  zrvfi_get_cheri_data(&raw, UNIT);

  // The field accessors take the struct wrapper by value, sharing the lbits
  // pointer.  Call them before KILL(raw).
  struct zRVFI_DII_Execution_Packet_Ext_CHERI pkt = {.zbits = raw};
  *out_cd_addr = z_get_RVFI_DII_Execution_Packet_Ext_CHERI_rvfi_cd_addr(pkt);
  *out_cd_wtag = z_get_RVFI_DII_Execution_Packet_Ext_CHERI_rvfi_cd_wtag(pkt);

  KILL(lbits)(&raw);
}

// ---------------------------------------------------------------------------
// DPI interface
// ---------------------------------------------------------------------------

// The generated model asks whether a data bus error was injected at this
// address. This bench uses the model's address map and never injects an
// additional data bus error.
extern "C" __attribute__((visibility("hidden"))) bool
cheriot_sail_cosim_data_error_armed(uint64_t, int64_t) {
  return false;
}

extern "C" struct zCapability znull_cap;

void cheriot_sail_cosim_init(const svBitVecVal *boot_addr_p) {
  uint32_t boot_addr = boot_addr_p[0];
  if (trace_enabled())
    fprintf(stderr, "[cheriot-sail] init: boot_addr=0x%08x\n", boot_addr);
  if (s_initialized) {
    if (trace_enabled())
      fprintf(
          stderr,
          "[cheriot-sail] init: re-initializing (calling model_fini first)\n");
    model_fini();
  }
  // CHERIoT-Ibex has no F/D and FS is read-only zero, so crt's
  // `csrs mstatus, 0x1e000` must not stick. legalize_mstatus() only clears FS
  // when Zfinx is on (riscv_sys_regs.sail), so fdext=false alone is not enough.
  // Side effect: Zfinx FP encodings would execute in Sail instead of trapping.
  // Must be set before zinit_model(): zinit_sys() reads them to build
  // misa/mstatus.
  rv_enable_fdext = false;
  rv_enable_zfinx = true;
  rv_enable_vext = false;
  // ibex performs misaligned loads/stores in hardware (split into two bus
  // accesses); the model must not trap on them. The sail-riscv platform default
  // is false.
  rv_enable_misaligned = true;
  rv_enable_writable_misa = false;
  if (trace_enabled())
    fprintf(stderr, "[cheriot-sail] init: calling model_init\n");
  model_init();
  if (trace_enabled())
    fprintf(stderr, "[cheriot-sail] init: calling zinit_model\n");
  zinit_model(UNIT);
  // Match ibex_cs_registers.sv MSTATUS_RST_VAL mpie=1 (Sail resets 0; both
  // legal). MPP is left at M on purpose: CHERIoT is M-mode only (misa.U=0
  // here), so the RTL's reset mpp=U is a finding, not a reset-value choice to
  // paper over. No generated MPIE setter: MPIE=bit 7.
  zmstatus.zbits |= UINT64_C(0x80);
  if (trace_enabled())
    fprintf(stderr, "[cheriot-sail] init: calling zext_rvfi_init\n");
  zext_rvfi_init(UNIT);
  if (trace_enabled())
    fprintf(stderr, "[cheriot-sail] init: zext_rvfi_init done\n");
  // Match the null capability metadata of the Ibex register-file reset.
  struct zCapability *const gprs[] = {&zx1,  &zx2,  &zx3,  &zx4,  &zx5,
                                      &zx6,  &zx7,  &zx8,  &zx9,  &zx10,
                                      &zx11, &zx12, &zx13, &zx14, &zx15};
  for (struct zCapability *r : gprs)
    *r = znull_cap;

  zmarchid = UINT64_C(0xCE1);
  zMSHWM = UINT64_C(0);
  zMSHWMB = UINT64_C(0);
  zMEPCC.zaddress = UINT64_C(0);
  zmepc = UINT64_C(0);
  zMTCC.zaddress = (uint64_t)(boot_addr & ~0xffu);

  // The testbench implements an 8 MiB RAM window and has no ROM.
  // These globals are in riscv_platform_impl.c, linked into our .so.
  rv_ram_base = UINT64_C(0x80000000);
  rv_ram_size = UINT64_C(0x800000);
  rv_rom_base = 0;
  rv_rom_size = 0;
  rv_htif_tohost = UINT64_C(0);
  rv_clint_base = UINT64_C(0);
  rv_clint_size = UINT64_C(0);

  // Set PC and mtvec to match CHERIoT-Ibex reset behaviour (from riscv_sim.c).
  // Ibex's reset PC is {boot_addr[31:8], 8'h80} (ibex_if_stage.sv PC_BOOT). The
  // per-step PC resync used to hide a model that started 0x80 early.
  zPC = (uint64_t)((boot_addr & ~0xffu) | 0x80u);
  zmtvec.zbits = (uint64_t)boot_addr;

  s_step_no = 0;
  s_errors.clear();
  have_exception = false;
  s_pcc_mtcc_loop = false;
  s_initialized = true;
  if (trace_enabled())
    fprintf(stderr, "[cheriot-sail] init: complete, PC=0x%08llx\n",
            (unsigned long long)zPC);
}

int cheriot_sail_cosim_step(const svBitVecVal *insn_p,
                            const svBitVecVal *mip_p) {
  const uint32_t insn = insn_p[0];
  const uint32_t pc = (uint32_t)zPC;
  assert(s_initialized && "cheriot_sail_cosim_init() must be called first");

  constexpr uint32_t kDiiMipMask = 0x888u;
  if (mip_p[0] & ~kDiiMipMask) {
    char message[80];
    snprintf(message, sizeof(message),
             "unsupported DII interrupt bits in mip=0x%08x", mip_p[0]);
    s_errors.emplace_back(message);
    return -1;
  }
  zmip.zbits = (zmip.zbits & ~uint64_t{kDiiMipMask}) | mip_p[0];

  if (trace_enabled()) {
    fprintf(stderr, "[cheriot-sail] step %lld: insn=0x%08x pc=0x%08x\n",
            (long long)s_step_no, insn, pc);
  }

  // Encode RVFI-DII instruction packet (Sail bitfield
  // RVFI_DII_Instruction_Packet):
  //   bits[31: 0] = rvfi_insn  (instruction word)
  //   bits[47:32] = rvfi_time  (step sequence number, 16-bit)
  //   bits[55:48] = rvfi_cmd   (0x01 = execute-instruction)
  //   bits[63:56] = reserved
  uint64_t pkt = (uint64_t)insn | ((uint64_t)(s_step_no & 0xffff) << 32) |
                 ((uint64_t)0x01 << 48);
  zrvfi_set_instr_packet(pkt);
  // Clear the execution output packet before each step (mirrors riscv_sim.c).
  zrvfi_zzero_exec_packet(UNIT);

  if (s_pcc_mtcc_loop) {
    // Each of these steps is a synchronous exception (a fetch fault to MTCC)
    // the model does not execute; Ibex records it in cpuctrlsts as any other
    // (ibex_cs_registers.sv:936-946).
    ibex_csr_sync_exception(UNIT);
    s_step_no++;
    return 0;
  }

  sail_int sail_step;
  CREATE(sail_int)(&sail_step);
  CONVERT_OF(sail_int, mach_int)(&sail_step, s_step_no);

  // Arm the longjmp recovery buffer so that sail_match_failure() (which fires
  // when the generated decoder can't match an illegal instruction encoding)
  // returns here rather than calling exit() and crashing the simulation.
  sail_recovery_buf_active = 1;
  int recovery = setjmp(sail_recovery_buf);
  bool stepped;
  if (recovery != 0) {
    // sail_match_failure or sail_assert fired inside zstep(): the model has no
    // behaviour for this instruction (an encoding its decoder cannot match, or
    // an internal assertion). Nothing can be compared, and the model's state is
    // whatever zstep() left. That is an error, not a skip: a silent skip would
    // pass every instruction the model cannot execute.
    sail_recovery_buf_active = 0;
    // sail_step was CREATE'd above; the longjmp bypassed KILL — free it now.
    KILL(sail_int)(&sail_step);
    char buf[480];
    snprintf(buf, sizeof(buf),
             "cheriot-sail model cannot execute insn=0x%08x at pc=0x%08x (step "
             "%lld, "
             "Sail %s): not compared",
             insn, pc, (long long)s_step_no, sail_recovery_msg);
    s_errors.emplace_back(buf);
    s_step_no++;
    return -1;
  }

  // zstep() returns false when a trap was taken before any instruction ran (a
  // fetch fault or an interrupt). That is not a model failure: riscv_sim.c's
  // RVFI-DII loop sends the trace regardless and only uses `stepped` to advance
  // its step counter, so the trap is compared below like any other.
  stepped = zstep(sail_step);
  sail_recovery_buf_active = 0;
  KILL(sail_int)(&sail_step);

  s_step_no++;

  // A Sail `throw` sets have_exception and unwinds zstep(); riscv_sim.c stops
  // there, and every later zstep() would return at once. Only the untagged
  // PCC/MTCC loop is expected; anything else is a real model error.
  if (have_exception) {
    have_exception = false;
    if (!zPCC.ztag && !zMTCC.ztag) {
      s_pcc_mtcc_loop = true;
      fprintf(stderr,
              "[cheriot-sail] step %lld: untagged PCC and MTCC, trap loop to "
              "0x%08llx "
              "until reset\n",
              (long long)(s_step_no - 1), (unsigned long long)zMTCC.zaddress);
      return 0;
    }
    s_errors.emplace_back(
        "cheriot-sail model raised a Sail exception at step " +
        std::to_string(s_step_no - 1));
    return -1;
  }

  // Sail reports asynchronous entry as a non-executing trap and writes its
  // cause to mcause. Its DII packet leaves intr unset. Distinguish entry from a
  // synchronous fetch fault here.
  return !stepped && cheriot_sail_cosim_get_trap() &&
                 (zmcause.zbits & UINT64_C(0x80000000))
             ? 1
             : 0;
}

uint32_t cheriot_sail_cosim_get_pc(void) {
  return s_pcc_mtcc_loop ? (uint32_t)zMTCC.zaddress : (uint32_t)zPC;
}

int cheriot_sail_cosim_get_num_errors(void) { return (int)s_errors.size(); }

const char *cheriot_sail_cosim_get_error(int index) {
  if (index < 0 || (size_t)index >= s_errors.size())
    return nullptr;
  return s_errors[(size_t)index].c_str();
}

void cheriot_sail_cosim_clear_errors(void) { s_errors.clear(); }

// Push the RTL's mcycle counter into the Sail model so that csrr mcycle
// returns the hardware value rather than Sail's own (frozen) counter.
void cheriot_sail_cosim_set_mcycle(uint64_t mcycle) { zmcycle = mcycle; }

void cheriot_sail_cosim_set_mhpmcounter(uint32_t idx, uint64_t value) {
  ibex_platform_set_mhpmcounter(idx, value);
}

void cheriot_sail_cosim_set_ic_scr_key_valid(svBit valid) {
  ibex_platform_set_ic_scr_key_valid(valid != 0);
}

// The build's MHPMCounterNum: which mhpmcounter/mhpmevent CSRs count and the
// mcounteren / mcountinhibit mask. Configuration, so set before init.
void cheriot_sail_cosim_set_mhpm_counter_num(uint32_t num) {
  ibex_platform_set_mhpm_counter_num(num);
}

// ---------------------------------------------------------------------------
// RVFI execution packet of the last step()
// ---------------------------------------------------------------------------

static uint64_t lbits_low64(lbits *v) { return (uint64_t)mpz_get_ui(*v->bits); }

uint32_t cheriot_sail_cosim_get_pc_wdata(void) {
  if (s_pcc_mtcc_loop)
    return (uint32_t)zMTCC.zaddress;
  return (uint32_t)z_get_RVFI_DII_Execution_Packet_PC_rvfi_pc_wdata(
      zrvfi_pc_data);
}

svBit cheriot_sail_cosim_get_trap(void) {
  if (s_pcc_mtcc_loop)
    return 1;
  return z_get_RVFI_DII_Execution_Packet_InstMetaData_rvfi_trap(
             zrvfi_inst_data) != 0;
}

// The privilege the model is at now, in the RISC-V encoding of rvfi_mode (0 U,
// 1 S, 3 M). Read before a step, it is the privilege the next instruction
// executes at. CHERIoT is M-mode only.
uint32_t cheriot_sail_cosim_get_priv(void) {
  switch (zcur_privilege) {
    case zUser:
      return 0;
    case zSupervisor:
      return 1;
    default:
      return 3;
  }
}

uint32_t cheriot_sail_cosim_get_rd_addr(void) {
  if (!zrvfi_int_data_present)
    return 0;
  return (uint32_t)z_get_RVFI_DII_Execution_Packet_Ext_Integer_rvfi_rd_addr(
      zrvfi_int_data);
}

uint32_t cheriot_sail_cosim_get_rd_wdata(void) {
  if (!zrvfi_int_data_present)
    return 0;
  return (uint32_t)z_get_RVFI_DII_Execution_Packet_Ext_Integer_rvfi_rd_wdata(
      zrvfi_int_data);
}

// Capability destination (rvfi_wC). cd_addr is 0 when the step wrote no
// capability register.
uint32_t cheriot_sail_cosim_get_cd_addr(void) {
  if (!zrvfi_cheri_data_present)
    return 0;
  uint64_t addr = 0, wtag = 0;
  get_cheri_output(&addr, &wtag);
  return (uint32_t)addr;
}

// CapBits: memory-format metadata in [63:32], address in [31:0].
uint64_t cheriot_sail_cosim_get_cd_wdata(void) {
  if (!zrvfi_cheri_data_present)
    return 0;
  lbits raw, v;
  CREATE(lbits)(&raw);
  CREATE(lbits)(&v);
  zrvfi_get_cheri_data(&raw, UNIT);
  struct zRVFI_DII_Execution_Packet_Ext_CHERI pkt = {.zbits = raw};
  z_get_RVFI_DII_Execution_Packet_Ext_CHERI_rvfi_cd_wdata(&v, pkt);
  uint64_t r = lbits_low64(&v);
  KILL(lbits)(&v);
  KILL(lbits)(&raw);
  return r;
}

svBit cheriot_sail_cosim_get_cd_wtag(void) {
  if (!zrvfi_cheri_data_present)
    return 0;
  uint64_t addr = 0, wtag = 0;
  get_cheri_output(&addr, &wtag);
  return (wtag & 1) != 0;
}

uint32_t cheriot_sail_cosim_get_mem_addr(void) {
  if (!zrvfi_mem_data_present)
    return 0;
  return (uint32_t)z_get_RVFI_DII_Execution_Packet_Ext_MemAccess_rvfi_mem_addr(
      zrvfi_mem_data);
}

// The RVFI memory record has no tag (rvfi_write records the data bits only), so
// the tag a capability store left behind is read from the model's tag memory,
// which holds one tag per 8-byte granule (addr_to_tag_addr: address >> 3).
// MTCC's tag now: a trap taken while it is clear is the core's fatal condition.
svBit cheriot_sail_cosim_get_mtcc_tag(void) { return zMTCC.ztag; }

svBit cheriot_sail_cosim_get_mem_wtag(void) {
  if (!zrvfi_mem_data_present)
    return 0;
  uint64_t addr = z_get_RVFI_DII_Execution_Packet_Ext_MemAccess_rvfi_mem_addr(
      zrvfi_mem_data);
  return read_tag_bool(addr >> 3);
}

uint32_t cheriot_sail_cosim_get_mem_rmask(void) {
  if (!zrvfi_mem_data_present)
    return 0;
  return (uint32_t)z_get_RVFI_DII_Execution_Packet_Ext_MemAccess_rvfi_mem_rmask(
      zrvfi_mem_data);
}

uint32_t cheriot_sail_cosim_get_mem_wmask(void) {
  if (!zrvfi_mem_data_present)
    return 0;
  return (uint32_t)z_get_RVFI_DII_Execution_Packet_Ext_MemAccess_rvfi_mem_wmask(
      zrvfi_mem_data);
}

// The data fields are wider than 64 bits in the model; a CHERIoT access is at
// most 8 bytes.
uint64_t cheriot_sail_cosim_get_mem_rdata(void) {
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

uint64_t cheriot_sail_cosim_get_mem_wdata(void) {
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
