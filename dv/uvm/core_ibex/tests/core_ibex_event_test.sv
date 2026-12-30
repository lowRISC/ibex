// Copyright lowRISC contributors.
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// The program accesses each word once, except for the write across reset.
// A transaction reaches the response sequence only after request and grant.
class core_ibex_event_response_seq extends ibex_mem_intf_response_seq;
  `uvm_object_utils(core_ibex_event_response_seq)
  `uvm_object_new

  typedef enum bit [31:0] {
    ResetWord = 32'h8008_0000,
    BadLoad   = 32'h8008_0004,
    BadStore  = 32'h8008_0008,
    BadIntg   = 32'h8008_000c,
    NmiWord   = 32'h8008_0010,
    TimerWord = 32'h8008_0014,
    DebugWord = 32'h8008_0018,
    FetchWord = 32'h8008_001c,
    DebugAck  = 32'h8008_0020
  } doorbell_e;

  mailbox #(doorbell_e) grants = new();

  virtual function void customize_response(ibex_mem_intf_seq_item response);
    doorbell_e addr;
    if (!$cast(addr, response.addr)) return;
    if ((response.read_write == READ) != (addr inside {BadLoad, BadIntg})) begin
      `uvm_fatal(`gfn, $sformatf("Wrong access type for %s", addr.name()))
    end
    case (addr)
      BadLoad, BadStore: response.error = 1;
      BadIntg: inject_intg_error();
      default: response.rvalid_delay = 32;
    endcase
    if (!grants.try_put(addr)) `uvm_fatal(`gfn, "Cannot queue grant")
  endfunction
endclass

// Keep a masked software interrupt pending while changing the other lines.
class core_ibex_event_irq_seq extends uvm_sequence #(irq_seq_item);
  `uvm_object_utils(core_ibex_event_irq_seq)
  `uvm_object_new
  bit software, timer, nmi;

  virtual task body();
    req = irq_seq_item::type_id::create("req");
    start_item(req);
    req.irq_software = software;
    req.irq_timer = timer;
    req.irq_nm = nmi;
    finish_item(req);
    get_response(rsp);
  endtask
endclass

class core_ibex_event_test extends core_ibex_base_test;
  `uvm_component_utils(core_ibex_event_test)
  `uvm_component_new

  typedef core_ibex_event_response_seq events_t;
  events_t events;
  bit completed, expect_bus_alert, saw_bus_alert;

  virtual function void build_phase(uvm_phase phase);
    super.build_phase(phase);
    events = events_t::type_id::create("events");
    events.is_dmem_seq = 1;
    vseq.data_intf_seq = events;
    cfg.disable_fetch_enable_seq = 1;
    cfg.enable_spurious_dside_responses = 0;
    dmem_cfg.enable_bad_intg_on_uninit_access = 0;
    timeout_in_cycles = 100000;
  endfunction

  task next_grant(events_t::doorbell_e expected);
    events_t::doorbell_e addr;
    events.grants.get(addr);
    if (addr != expected) begin
      `uvm_fatal(`gfn, $sformatf("Expected %s, got %s", expected.name(), addr.name()))
    end
    `uvm_info(`gfn, $sformatf("Granted %s", addr.name()), UVM_LOW)
  endtask

  task drive_irq(bit software, bit timer, bit nmi);
    core_ibex_event_irq_seq irq = core_ibex_event_irq_seq::type_id::create("irq");
    irq.software = software;
    irq.timer = timer;
    irq.nmi = nmi;
    irq.start(env.vseqr.irq_seqr);
  endtask

  // Replace the blanket alert check only around the corrupted load.
  task watch_alerts();
    forever begin
      @(dut_vif.dut_cb);
      if (expect_bus_alert) begin
        if (dut_vif.dut_cb.alert_minor || dut_vif.dut_cb.alert_major_internal)
          `uvm_fatal(`gfn, "Unexpected internal or minor alert")
        if (dut_vif.dut_cb.alert_major_bus) saw_bus_alert = 1;
      end
    end
  endtask

  virtual task send_stimulus();
    fork
      super.send_stimulus();
      watch_alerts();
    join_none
    if ($test$plusargs("reset_on_grant")) begin
      next_grant(events_t::ResetWord);
      dut_vif.dut_cb.fetch_enable <= ibex_pkg::IbexMuBiOff;
      clk_vif.apply_reset(.reset_width_clks(100));
      dut_vif.dut_cb.fetch_enable <= ibex_pkg::IbexMuBiOn;
      next_grant(events_t::ResetWord);
      completed = 1;
      return;
    end
    next_grant(events_t::BadLoad);
    next_grant(events_t::BadStore);
    drive_irq(1, 0, 0);
    next_grant(events_t::NmiWord);
    drive_irq(1, 0, 1);
    clk_vif.wait_clks(48);
    drive_irq(1, 0, 0);
    next_grant(events_t::TimerWord);
    drive_irq(1, 1, 0);
    clk_vif.wait_clks(48);
    drive_irq(1, 0, 0);
    next_grant(events_t::DebugWord);
    dut_vif.dut_cb.debug_req <= 1;
    next_grant(events_t::DebugAck);
    dut_vif.dut_cb.debug_req <= 0;
    next_grant(events_t::FetchWord);
    dut_vif.dut_cb.fetch_enable <= ibex_pkg::IbexMuBiOff;
    clk_vif.wait_clks(48);
    dut_vif.dut_cb.fetch_enable <= ibex_pkg::IbexMuBiOn;
    drive_irq(0, 0, 0);
    next_grant(events_t::BadIntg);
    expect_bus_alert = 1;
    `DV_ASSERT_CTRL_REQ("tb_no_alerts_triggered", 1'b0)
    clk_vif.wait_clks(32);
    `DV_ASSERT_CTRL_REQ("tb_no_alerts_triggered", 1'b1)
    expect_bus_alert = 0;
    completed = 1;
  endtask

  virtual task wait_for_test_done();
    super.wait_for_test_done();
    if (!completed || events.grants.num() != 0 ||
        (!$test$plusargs("reset_on_grant") && !saw_bus_alert))
      `uvm_fatal(`gfn, "Missing stimulus, missing bus alert or extra grant")
  endtask
endclass
