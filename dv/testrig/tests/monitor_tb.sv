// Copyright lowRISC contributors.
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
`timescale 1ns/1ps
module monitor_tb;
  import uvm_pkg::*;
  import ibex_rvfi_pkg::*;
  `include "uvm_macros.svh"

  bit clk;
  always #5 clk = !clk;
  core_ibex_rvfi_if bus(clk);

  class event_seq extends uvm_sequence;
    `uvm_object_utils(event_seq)
    virtual core_ibex_rvfi_if vif;
    int sample;
    function new(string name = "event_seq");
      super.new(name);
    endfunction

    task drive(logic rst, logic valid, logic irq, int order);
      @(negedge vif.clk);
      vif.reset = rst;
      vif.valid = valid;
      vif.ext_irq_valid = irq;
      vif.order = order;
    endtask

    virtual task body();
      vif.insn = 32'h13;
      vif.trap = 0;
      vif.intr = 0;
      vif.mode = 3;
      vif.pc_rdata = 'h80;
      vif.rd_addr = 0;
      vif.mem_rmask = 0;
      vif.mem_wmask = 0;
      drive(1, 0, 0, 0);
      drive(0, 0, 0, 0);
      drive(0, 1, 0, 1);
      drive(0, 0, 1, 2);
      // One malformed cycle per negative run, followed by a known retirement.
      case (sample)
        0: drive(0, 0, 0, 3);
        1: drive(0, 1'bx, 1, 3);
        2: drive(0, 1, 1'bz, 3);
        3: drive(1, 1, 0, 3);
        default: `uvm_fatal("CASE", "Use +sample=0..3")
      endcase
      drive(0, 1, 1, 4);
      drive(0, 1, 0, 5);
      repeat (3) drive(0, 0, 0, 6);
    endtask
  endclass

  class monitor_test extends uvm_test;
    `uvm_component_utils(monitor_test)
    ibex_rvfi_monitor mon;
    uvm_analysis_imp #(ibex_rvfi_seq_item, monitor_test) sink;
    string seen;

    function new(string name, uvm_component parent);
      super.new(name, parent);
    endfunction

    virtual function void build_phase(uvm_phase phase);
      super.build_phase(phase);
      mon = ibex_rvfi_monitor::type_id::create("mon", this);
      sink = new("sink", this);
    endfunction

    virtual function void connect_phase(uvm_phase phase);
      super.connect_phase(phase);
      mon.item_collected_port.connect(sink);
    endfunction

    function void write(ibex_rvfi_seq_item item);
      seen = {seen, $sformatf(" %0d/%0b", item.order, item.irq_only)};
    endfunction

    virtual task run_phase(uvm_phase phase);
      event_seq seq = new();
      phase.raise_objection(this);
      if (!uvm_config_db#(virtual core_ibex_rvfi_if)::get(this, "", "rvfi_if", seq.vif))
        `uvm_fatal("SETUP", "Missing RVFI interface")
      if (!$value$plusargs("sample=%d", seq.sample)) seq.sample = 0;
      seq.start(null);
      `uvm_info("SAMPLES", $sformatf("case=%0d order/irq_only:%s", seq.sample, seen), UVM_NONE)
      if (seen != " 1/0 2/1 4/0 5/0") `uvm_error("STREAM", "Unexpected RVFI publication")
      phase.drop_objection(this);
    endtask
  endclass

  initial begin
    bus.reset = 1;
    bus.valid = 0;
    bus.ext_irq_valid = 0;
    uvm_config_db#(virtual core_ibex_rvfi_if)::set(null, "*", "rvfi_if", bus);
    run_test("monitor_test");
  end
  initial #5000 $fatal(1, "Timeout waiting for monitor test");
endmodule
