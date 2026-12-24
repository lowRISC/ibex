// Copyright lowRISC contributors.
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Compares every retired instruction of a DII run against a Sail reference model stepped with the
// instruction word the driver injected (injected()), never the word the core reports: the core's
// rvfi_insn is checked against it instead, so a core that executes something other than what it
// was given, or retires an instruction twice or not at all, is a mismatch. The base class holds the
// flow; a flavour subclass supplies the model and is selected with a factory override, e.g.
//   +uvm_set_type_override=ibex_dii_scoreboard,ibex_dii_cheriot_sail_scoreboard
//
// The comparison itself (trap, next PC, integer and capability destination, memory access, and
// every exclusion) lives in ibex_sail_rvfi_cmp, shared with the UVM cosim's RISC-V Sail checker.
//
// Both models sample the DII interrupt stimulus on every step. An entry reported by Sail
// precedes the first handler instruction on Ibex RVFI, so the word is stepped at the vector.
// Privilege: every retirement's rvfi_mode (the privilege the instruction executed at) must be the
// model's privilege before it steps that instruction, after any interrupt entry. In the RISC-V
// flavour this is how a U-mode entry (an mret with mstatus.MPP = U) or return is checked where it
// happens, not only by a later trap or CSR result; in the CHERIoT flavour the model is M-mode only.
//
// Plusargs (to prove the checks can fail):
//   +dii_sb_corrupt=<n>             corrupt the RTL side of the n-th retired instruction (1-based)
//                                   that exercises the chosen field
//   +dii_sb_corrupt_field=<field>   rd | pc | trap | mem | insn | rdtag | wtag | intr | mode
//                                   (default rd; rdtag/wtag require the CHERIoT flavour)
//   +dii_sb_max_errors=<n>          print the first n mismatches (default 100); count all
//
// Diagnosis:
//   +dii_sb_history=<n>             after each of the first 10 printed mismatches, print the last n
//                                   compared retirements and resets (RTL side: pc, insn, rs1, rd,
//                                   trap), oldest first (default 16; 0 disables). A mismatch on a
//                                   read often comes from an earlier write the two sides kept
//                                   differently, which the mismatch line alone does not show.
class ibex_dii_scoreboard extends uvm_scoreboard;
  `uvm_component_utils(ibex_dii_scoreboard)

  uvm_analysis_imp #(ibex_rvfi_seq_item, ibex_dii_scoreboard) rvfi_imp;

  typedef ibex_sail_rvfi_cmp::model_result_t model_result_t;

  protected virtual clk_rst_if clk_vif;
  protected ibex_sail_rvfi_cmp cmp;

  int unsigned num_steps;
  int unsigned num_mismatches;
  // Retirements seen, counted across resets: each mismatch names its retirement, so a grader can
  // tie it to a requested corruption even when a PC recurs in a loop or after a reset.
  int unsigned num_retired;

  // Words the core has taken (dii_ack) and not yet retired, oldest first.
  protected bit [31:0] injected_q[$];
  // The DII interrupt lines as mip bits (3 MSIP, 7 MTIP, 11 MEIP), as the driver drives them.
  protected bit [31:0] irq_mip;
  int unsigned num_interrupts;
  // Only the first max_errors mismatches are printed; one divergence usually cascades.
  int unsigned max_errors = 100;
  // The last history_len retirements and resets, oldest first (+dii_sb_history).
  int unsigned history_len = 16;
  protected string history_q[$];
  // Per test: the model took a trap with an invalid trap vector (the core's fatal condition), and
  // the core's public major internal alert rose (event from core_ibex_testrig_tb_top).
  protected bit          fatal_predicted, fatal_seen;
  protected int unsigned fatal_ret;
  protected bit [31:0]   fatal_pc, fatal_insn;
  protected uvm_event    alert_major_internal_ev;

  function new(string name, uvm_component parent);
    super.new(name, parent);
    rvfi_imp = new("rvfi_imp", this);
    cmp      = ibex_sail_rvfi_cmp::type_id::create("cmp");
  endfunction

  // ---- Flavour hooks ------------------------------------------------------------------------

  virtual function bit is_cheriot();
    `uvm_fatal(`gfn, {"No DII scoreboard selected: override ibex_dii_scoreboard with ",
                      "ibex_dii_riscv_sail_scoreboard or ibex_dii_cheriot_sail_scoreboard"})
    return 1'b0;
  endfunction

  // (Re)initialise the model to the core's reset state, with empty memory.
  virtual function void model_init();
  endfunction

  // The model's privilege now, as rvfi_mode encodes it (0 U, 1 S, 3 M).
  virtual function bit [1:0] model_priv();
    return 2'b11;
  endfunction

  // Whether the model's trap vector can be taken without the core's fatal alert.
  virtual function bit model_trap_vector_valid();
    return 1'b1;
  endfunction

  // Step the model over one retired instruction, executing insn. Flavour-specific checks append
  // to errs.
  virtual function void model_step(ibex_rvfi_seq_item item, bit [31:0] insn,
                                   output model_result_t res, ref string errs[$]);
    res = '{default: '0};
  endfunction

  // The core's MHPMCounterNum (core_ibex_testrig_tb_top.sv, ibex_configs.yaml): which event
  // counters exist, in both models (their platform CSRs, set before each init).
  int mhpm_counter_num;

  // ---- Common ---------------------------------------------------------------------------------

  virtual function void build_phase(uvm_phase phase);
    string cfg_err;
    super.build_phase(phase);
    void'(is_cheriot());
    if (!uvm_config_db#(virtual clk_rst_if)::get(this, "", "clk_if", clk_vif)) begin
      `uvm_fatal(`gfn, "clk_if must be provided")
    end
    cfg_err = cmp.configure_corruption("dii_sb");
    if (cfg_err != "") `uvm_fatal(`gfn, cfg_err)
    void'($value$plusargs("dii_sb_max_errors=%d", max_errors));
    void'($value$plusargs("dii_sb_history=%d", history_len));
    if (!uvm_config_db#(int)::get(this, "", "mhpm_counter_num", mhpm_counter_num)) begin
      `uvm_fatal(`gfn, "mhpm_counter_num must be set by the testbench top")
    end
    alert_major_internal_ev = uvm_event_pool::get_global("alert_major_internal");
  endfunction

  protected function void add_history(string line);
    if (history_len == 0) return;
    history_q.push_back(line);
    while (history_q.size() > history_len) void'(history_q.pop_front());
  endfunction

  virtual task run_phase(uvm_phase phase);
    model_init();
    // Every DII test ends in a core reset; the model must start the next one from reset too.
    // Re-initialise on reset release, not assertion: the monitor delivers each retirement a
    // cycle late (clocking block), and the driver asserts reset on exactly that cycle, so on
    // negedge the test's last instruction has not been stepped yet.
    clk_vif.wait_for_reset();
    fork
      forever begin
        alert_major_internal_ev.wait_trigger();
        fatal_seen = 1'b1;
      end
    join_none
    forever begin
      @(posedge clk_vif.rst_n);
      check_fatal_alert();
      // Every test ends with all its instructions retired (the driver drains before the reset).
      if (injected_q.size() != 0) begin
        report_mismatch(num_retired, 32'h0, injected_q[0], $sformatf(
            "%0d injected instruction(s) never retired before the reset, first 0x%08x",
            injected_q.size(), injected_q[0]));
        injected_q.delete();
      end
      model_init();
      cmp.reset();
      irq_mip   = '0;
      add_history($sformatf("-- reset released @ %0t: core and model reset --", $time));
    end
  endtask

  // Called by the driver for every word the core takes.
  function void injected(bit [31:0] insn);
    injected_q.push_back(insn);
  endfunction

  // Called by the driver when it raises or clears interrupt lines.
  function void set_irq_mip(bit [31:0] mip);
    irq_mip = mip;
  endfunction

  // Pairs a retirement with the oldest injected word and returns the word to step the model with.
  // Returns 0 if nothing was injected (the retirement cannot be compared).
  //   - A compressed instruction is reported on RVFI zero-extended ({16'b0, insn[15:0]}).
  //   - Zcmp (cm.push/pop/mv*) retires as several micro-ops. rvfi_insn is the micro-op and
  //     expanded_insn the injected halfword; the word is consumed by the last micro-op, or by one
  //     that traps. No reference model implements Zcmp, so the model executes the core's
  //     micro-ops: their execution is compared, the expansion itself is not (UVM
  //     zcmp_push_pop_mv and riscv-dv check it against Spike).
  protected function bit take_injected(ibex_rvfi_seq_item rtl, output bit [31:0] step_insn,
                                       ref string errs[$]);
    bit [31:0] inj;
    if (injected_q.size() == 0) begin
      errs.push_back("retired an instruction that was never injected");
      return 1'b0;
    end
    inj = injected_q[0];
    if (rtl.expanded_insn_valid) begin
      if (rtl.expanded_insn != inj[15:0]) begin
        errs.push_back($sformatf("insn: micro-op of 0x%04x retired, injected 0x%08x",
                                 rtl.expanded_insn, inj));
      end
      step_insn = rtl.insn;
      if (rtl.expanded_insn_last || rtl.trap) void'(injected_q.pop_front());
    end else begin
      step_insn = (inj[1:0] != 2'b11) ? {16'b0, inj[15:0]} : inj;
      if (rtl.insn != step_insn) begin
        errs.push_back($sformatf("insn: rtl retired 0x%08x, injected 0x%08x", rtl.insn, inj));
      end
      void'(injected_q.pop_front());
    end
    return 1'b1;
  endfunction

  // After a model step: a trap or interrupt entry through an invalid vector must raise the alert.
  protected function void predict_fatal(ibex_rvfi_seq_item rtl, model_result_t model);
    if (!model.trap || fatal_predicted || model_trap_vector_valid()) return;
    fatal_predicted = 1'b1;
    fatal_ret       = num_retired;
    fatal_pc        = rtl.pc;
    fatal_insn      = rtl.insn;
    `uvm_info(`gfn, $sformatf("retirement %0d pc=0x%08x insn=0x%08x: %s", num_retired, rtl.pc,
                              rtl.insn, "trap with MTCC untagged, major internal alert expected"),
              UVM_NONE)
  endfunction

  // At the end of each test: the alert rose exactly when the model predicted it.
  protected function void check_fatal_alert();
    if (fatal_predicted && !fatal_seen) begin
      report_mismatch(fatal_ret, fatal_pc, fatal_insn,
                      "major internal alert: rtl=0 model=1 (trap with an invalid vector)");
    end else if (fatal_seen && !fatal_predicted) begin
      report_mismatch(num_retired, 32'h0, 32'h0, "major internal alert: rtl=1 model=0");
    end
    fatal_predicted = 1'b0;
    fatal_seen      = 1'b0;
  endfunction

  protected function void report_mismatch(int unsigned retirement, bit [31:0] pc, bit [31:0] insn,
                                         string msg);
    num_mismatches++;
    if (num_mismatches <= max_errors) begin
      `uvm_error(`gfn, $sformatf("retirement %0d pc=0x%08x insn=0x%08x: %s", retirement, pc, insn,
                                 msg))
      if (num_mismatches <= 10 && history_q.size() != 0) begin
        string h = $sformatf("last %0d retirements before it (RTL side, oldest first):",
                             history_q.size());
        foreach (history_q[i]) h = {h, "\n    ", history_q[i]};
        `uvm_info(`gfn, h, UVM_NONE)
      end
      if (num_mismatches == max_errors) begin
        `uvm_info(`gfn, $sformatf("%0d mismatches: further ones are counted, not printed",
                                  max_errors), UVM_NONE)
      end
    end
  endfunction

  virtual function void write(ibex_rvfi_seq_item item);
    ibex_rvfi_seq_item rtl;
    model_result_t     model;
    string             errs[$];
    string             info;
    bit [31:0]         step_insn;

    if (item.irq_only) return;

    num_retired++;
    rtl = cmp.maybe_corrupt(item, info);
    if (info != "") begin
      `uvm_info(`gfn, $sformatf("+dii_sb_corrupt: retirement %0d: %s", num_retired, info), UVM_NONE)
    end
    if (take_injected(rtl, step_insn, errs)) begin
      bit entered;
      cmp.check_trap_target(rtl, errs);
      model_step(rtl, step_insn, model, errs);
      predict_fatal(rtl, model);
      entered = model.async_entry;
      if (entered) begin
        num_interrupts++;
        if (model.pc_wdata != rtl.pc) begin
          errs.push_back($sformatf("interrupt vector: rtl=0x%08x model=0x%08x",
                                  rtl.pc, model.pc_wdata));
        end
        model_step(rtl, step_insn, model, errs);
        predict_fatal(rtl, model);
        if (model.async_entry) errs.push_back("second interrupt before the handler instruction");
      end
      if (entered != rtl.intr) begin
        errs.push_back($sformatf("interrupt entry: rtl=%0b Sail=%0b pending=0x%08x",
                                rtl.intr, entered, irq_mip));
      end
      if (rtl.mode != model.mode) begin
        errs.push_back($sformatf("privilege: rtl=%0d model=%0d", rtl.mode, model.mode));
      end
      if (rtl.pc != model.pc_rdata) begin
        errs.push_back($sformatf("instruction PC: rtl=0x%08x model=0x%08x",
                                rtl.pc, model.pc_rdata));
      end
      cmp.compare(rtl, model, errs);
      num_steps++;
    end

    foreach (errs[i]) report_mismatch(num_retired, rtl.pc, rtl.insn, errs[i]);
    add_history($sformatf("pc=0x%08x insn=0x%08x rs1=x%0d:0x%08x rd=x%0d:0x%08x%s%s", rtl.pc,
                          rtl.insn, rtl.rs1_addr, rtl.rs1_data, rtl.rd_addr, rtl.rd_wdata,
                          rtl.trap ? " trap" : "", errs.size() != 0 ? " MISMATCH" : ""));
  endfunction

  virtual function void check_phase(uvm_phase phase);
    string never_applied;
    super.check_phase(phase);
    check_fatal_alert();
    if (num_steps == 0) begin
      `uvm_error(`gfn, "No instructions were compared: the run checked nothing")
    end
    never_applied = cmp.corruption_never_applied("dii_sb");
    if (never_applied != "") `uvm_error(`gfn, never_applied)
  endfunction

  virtual function void report_phase(uvm_phase phase);
    super.report_phase(phase);
    `uvm_info(`gfn, $sformatf("%s: %0d instructions compared, %0d interrupts taken, %0d mismatches",
                              get_type_name(), num_steps, num_interrupts, num_mismatches), UVM_NONE)
  endfunction
endclass : ibex_dii_scoreboard

class ibex_dii_cheriot_sail_scoreboard extends ibex_dii_scoreboard;
  `uvm_component_utils(ibex_dii_cheriot_sail_scoreboard)
  `uvm_component_new

  // Matches BOOT_ADDR in core_ibex_testrig_tb_top.sv.
  localparam bit [31:0] BootAddr = 32'h8000_0000;

  virtual function bit is_cheriot();
    return 1'b1;
  endfunction

  virtual function void model_init();
    // Re-initialising also frees the model's memory (model_fini -> cleanup_rts -> kill_mem).
    cheriot_sail_cosim_set_mhpm_counter_num(mhpm_counter_num);
    cheriot_sail_cosim_init(BootAddr);
  endfunction

  virtual function bit [1:0] model_priv();
    return 2'(cheriot_sail_cosim_get_priv());
  endfunction

  // CHERIoT-Ibex raises its fatal alert on a trap taken while MTCC is untagged.
  virtual function bit model_trap_vector_valid();
    return cheriot_sail_cosim_get_mtcc_tag();
  endfunction

  virtual function void model_step(ibex_rvfi_seq_item item, bit [31:0] insn,
                                   output model_result_t res, ref string errs[$]);
    res = '{default: '0};
    // The model's counters do not advance on their own; later arithmetic on a mcycle read would
    // otherwise diverge.
    cheriot_sail_cosim_set_mcycle(item.mcycle);
    for (int i = 0; i < 10; i++) begin
      cheriot_sail_cosim_set_mhpmcounter(3 + i, {item.mhpmcountersh[i], item.mhpmcounters[i]});
    end
    cheriot_sail_cosim_set_ic_scr_key_valid(item.ic_scr_key_valid);
    cheriot_sail_cosim_clear_errors();
    res.mode       = model_priv();
    res.pc_rdata   = cheriot_sail_cosim_get_pc();
    res.async_entry = cheriot_sail_cosim_step(insn, irq_mip) == 1;
    for (int i = 0; i < cheriot_sail_cosim_get_num_errors(); i++) begin
      errs.push_back(cheriot_sail_cosim_get_error(i));
    end

    res.trap      = cheriot_sail_cosim_get_trap();
    res.pc_wdata  = cheriot_sail_cosim_get_pc_wdata();
    // DPI getters return 32/64-bit words; the model's register numbers are 5-bit, masks 8-bit.
    res.rd_addr   = 5'(cheriot_sail_cosim_get_rd_addr());
    res.rd_wdata  = cheriot_sail_cosim_get_rd_wdata();
    res.cd_addr   = 5'(cheriot_sail_cosim_get_cd_addr());
    res.cd_wdata  = cheriot_sail_cosim_get_cd_wdata();
    res.cd_wtag   = cheriot_sail_cosim_get_cd_wtag();
    res.mem_addr  = cheriot_sail_cosim_get_mem_addr();
    res.mem_rmask = 8'(cheriot_sail_cosim_get_mem_rmask());
    res.mem_wmask = 8'(cheriot_sail_cosim_get_mem_wmask());
    res.mem_rdata = cheriot_sail_cosim_get_mem_rdata();
    res.mem_wdata = cheriot_sail_cosim_get_mem_wdata();
    res.mem_wtag  = cheriot_sail_cosim_get_mem_wtag();
  endfunction
endclass : ibex_dii_cheriot_sail_scoreboard

class ibex_dii_riscv_sail_scoreboard extends ibex_dii_scoreboard;
  `uvm_component_utils(ibex_dii_riscv_sail_scoreboard)
  `uvm_component_new

  // Matches BOOT_ADDR in core_ibex_testrig_tb_top.sv.
  localparam bit [31:0] BootAddr = 32'h8000_0000;

  virtual function bit is_cheriot();
    return 1'b0;
  endfunction

  // Must match DataMemBase / DataMemSize in core_ibex_testrig_tb_top.sv (the bridge's defaults).
  localparam bit [31:0] RamBase = 32'h8000_0000;
  localparam bit [31:0] RamSize = 32'h0080_0000;

  // The core's PMP configuration, from core_ibex_testrig_tb_top.sv (ibex_configs.yaml). Without
  // it the model has no PMP entries (the bridge's default) while the core has PMPNumRegions of
  // them: pmpcfg*/pmpaddr* accesses would then be illegal on the model and legal on the core.
  int pmp_num_regions = 0;
  int pmp_granularity = 0;
  // RV32B != RV32BNone: misa.B (compliance.rst lists B as a configurable extension).
  int rv32b_enabled = 0;

  virtual function void build_phase(uvm_phase phase);
    super.build_phase(phase);
    if (!uvm_config_db#(int)::get(this, "", "pmp_num_regions", pmp_num_regions) ||
        !uvm_config_db#(int)::get(this, "", "pmp_granularity", pmp_granularity) ||
        !uvm_config_db#(int)::get(this, "", "rv32b_enabled", rv32b_enabled)) begin
      `uvm_fatal(`gfn, {"pmp_num_regions / pmp_granularity / rv32b_enabled must be set by the ",
                        "testbench top"})
    end
  endfunction

  virtual function void model_init();
    // Applied by the init that follows; repeated each time as init re-reads it.
    riscv_sail_cosim_configure(RamBase, RamSize, pmp_num_regions, pmp_granularity);
    riscv_sail_cosim_set_misa_b(rv32b_enabled != 0);
    riscv_sail_cosim_set_mhpm_counter_num(mhpm_counter_num);
    riscv_sail_cosim_init(BootAddr);
  endfunction

  virtual function bit [1:0] model_priv();
    return 2'(riscv_sail_cosim_get_priv());
  endfunction

  static function bit [31:0] zcb_to_32(bit [15:0] c);
    bit [4:0] r1 = {2'b01, c[9:7]};  // rs1' / rd' (x8-x15)
    bit [4:0] r2 = {2'b01, c[4:2]};  // rd' of a load, rs2' of a store or c.mul
    if (c[1:0] == 2'b00 && c[15:13] == 3'b100 && !c[12]) begin
      unique case (c[11:10])
        2'b00: return {10'b0, c[5], c[6], r1, 3'b100, r2, 7'h03};          // c.lbu -> lbu
        2'b01: return {10'b0, c[5], 1'b0, r1, c[6] ? 3'b001 : 3'b101, r2,  // c.lh / c.lhu
                       7'h03};
        2'b10: return {7'b0, r2, r1, 3'b000, 3'b0, c[5], c[6], 7'h23};     // c.sb -> sb
        2'b11: return c[6] ? 32'h0 :                                         // c.sh -> sh
                             {7'b0, r2, r1, 3'b001, 3'b0, c[5], 1'b0, 7'h23};
      endcase
    end
    if (c[1:0] == 2'b01 && c[15:10] == 6'b100111) begin
      if (c[6:5] == 2'b10) return {7'b0000001, r2, r1, 3'b000, r1, 7'h33};  // c.mul -> mul
      if (c[6:5] == 2'b11) begin
        unique case (c[4:2])
          3'b000:  return {12'h0ff, r1, 3'b111, r1, 7'h13};                  // c.zext.b -> andi
          3'b001:  return {12'h604, r1, 3'b001, r1, 7'h13};                  // c.sext.b -> sext.b
          3'b010:  return {12'h080, r1, 3'b100, r1, 7'h33};                  // c.zext.h -> zext.h
          3'b011:  return {12'h605, r1, 3'b001, r1, 7'h13};                  // c.sext.h -> sext.h
          3'b101:  return {12'hfff, r1, 3'b100, r1, 7'h13};                  // c.not -> xori -1
          default: return 32'h0;                                             // RV64 / reserved
        endcase
      end
    end
    return 32'h0;
  endfunction

  // Instructions the model lacks are stepped as 32-bit equivalents: Zcmp micro-ops (the core's own,
  // see take_injected) and Zcb (zcb_to_32). The model then advances its PC by 4, where the
  // architecture has a micro-op before the last leave the PC on the cm.* halfword and the last
  // one, or a Zcb instruction, advance it by 2. Fixed up from the model's own PC, never the DUT's;
  // jumps (cm.popret's ret) and traps go where the model sent them.
  virtual function void model_step(ibex_rvfi_seq_item item, bit [31:0] insn,
                                   output model_result_t res, ref string errs[$]);
    bit [31:0] model_insn = insn;
    bit [31:0] pc_before, next_pc;
    bit        stepped_as_32;
    res = '{default: '0};
    stepped_as_32 = item.expanded_insn_valid;
    if (!stepped_as_32 && insn[1:0] != 2'b11 && zcb_to_32(insn[15:0]) != 0) begin
      model_insn    = zcb_to_32(insn[15:0]);
      stepped_as_32 = 1'b1;
    end
    pc_before = riscv_sail_cosim_get_pc();
    riscv_sail_cosim_set_mcycle(item.mcycle);
    // Bench inputs of Ibex's CSRs in the model's platform (ibex_platform_csrs.c), as in the
    // CHERIoT flavour: what the HPM counters counted and the scrambling-key handshake.
    for (int i = 0; i < 10; i++) begin
      riscv_sail_cosim_set_mhpmcounter(3 + i, {item.mhpmcountersh[i], item.mhpmcounters[i]});
    end
    riscv_sail_cosim_set_ic_scr_key_valid(item.ic_scr_key_valid);
    riscv_sail_cosim_clear_errors();
    res.mode       = model_priv();
    res.pc_rdata   = pc_before;
    res.async_entry = riscv_sail_cosim_step(model_insn, irq_mip) == 1;
    for (int i = 0; i < riscv_sail_cosim_get_num_errors(); i++) begin
      errs.push_back(riscv_sail_cosim_get_error(i));
    end

    res.trap      = riscv_sail_cosim_get_trap();
    res.pc_wdata  = riscv_sail_cosim_get_pc_wdata();
    if (stepped_as_32 && !res.async_entry && !res.trap && res.pc_wdata == pc_before + 32'd4) begin
      next_pc = (item.expanded_insn_valid && !item.expanded_insn_last) ? pc_before
                                                                       : pc_before + 32'd2;
      riscv_sail_cosim_set_pc(next_pc);
      res.pc_wdata = next_pc;
    end
    res.rd_addr   = 5'(riscv_sail_cosim_get_rd_addr());
    res.rd_wdata  = riscv_sail_cosim_get_rd_wdata();
    res.mem_addr  = riscv_sail_cosim_get_mem_addr();
    res.mem_rmask = 8'(riscv_sail_cosim_get_mem_rmask());
    res.mem_wmask = 8'(riscv_sail_cosim_get_mem_wmask());
    res.mem_rdata = riscv_sail_cosim_get_mem_rdata();
    res.mem_wdata = riscv_sail_cosim_get_mem_wdata();
  endfunction
endclass : ibex_dii_riscv_sail_scoreboard
