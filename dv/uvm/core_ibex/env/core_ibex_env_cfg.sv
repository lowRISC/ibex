// Copyright lowRISC contributors.
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

class core_ibex_env_cfg extends uvm_object;

  virtual clk_rst_if              ibex_clk_vif;
  virtual core_ibex_dut_probe_if  ibex_dut_vif;

  bit                           enable_mem_intg_err;
  bit                           enable_irq_single_seq;
  bit                           enable_irq_multiple_seq;
  bit                           enable_irq_nmi_seq;
  bit                           enable_nested_irq;
  bit                           enable_debug_seq;
  bit                           disable_fetch_enable_seq;
  // +cheriot_enable_on_write=<hex addr>: raise cheriot_enable_i cheriot_enable_delay cycles after
  // the program writes to <addr>, so that a test can switch to CHERIoT mode while running.
  bit[31:0]                     cheriot_enable_on_write;
  // +cheriot_disable_on_write=<hex addr>: after the switch, lower the pin again the same way after
  // a write to <addr>. The pin is one-way, so only a test that must fail uses this.
  bit[31:0]                     cheriot_disable_on_write;
  int unsigned                  cheriot_enable_delay = 6;
  // +irq_on_write=<hex addr>: a write of v to <addr> drives the interrupt lines named by v in the
  // mip layout (3 software, 7 timer, 11 external, 30:16 fast) irq_on_write_delay cycles later.
  bit[31:0]                     irq_on_write;
  int unsigned                  irq_on_write_delay = 50;
  // +err_on_write=<hex addr>: after a write of v to <addr>, every access to the word at v[31:2]
  // gets a bus error, on the instruction side if v[0] is set, else on the data side. 0 clears it.
  bit[31:0]                     err_on_write;
  bit                           disable_cosim;
  bit[31:0]                     max_interval;
  bit                           require_signature_addr;
  string                        signature_addr_str;
  bit[31:0]                     signature_addr;
  rand scrambling_key_agent_cfg scrambling_key_cfg;

  // Double-Fault detection in scoreboard
  bit                          enable_double_fault_detector = 1;
  int unsigned                 double_fault_threshold_consecutive = 100;
  int unsigned                 double_fault_threshold_total = 1000;
  // If '1', reaching either threshold fatally ends the test.
  // If '0', we end the test with a pass.
  bit                          is_double_fault_detected_fatal = 1;
  // If '1', reaching the timeout in seconds fatally ends the test.
  // If '0', we end the test with a pass.
  bit                          is_timeout_s_fatal = 1;
  // If '1' core_ibex_vseq will randomly choose to enable spurious responses in the data side memory
  // agent. This will also disable assertions that check the memory interface protocol as spurious
  // responses violate them.
  bit                          enable_spurious_dside_responses = 1;

  // If spurious responses are enabled what percentage of tests will enable them
  int unsigned spurious_response_pct = 20;


  `uvm_object_utils_begin(core_ibex_env_cfg)
    `uvm_field_int(enable_double_fault_detector, UVM_DEFAULT)
    `uvm_field_int(is_double_fault_detected_fatal, UVM_DEFAULT)
    `uvm_field_int(enable_mem_intg_err,   UVM_DEFAULT)
    `uvm_field_int(enable_irq_single_seq,   UVM_DEFAULT)
    `uvm_field_int(enable_irq_multiple_seq,   UVM_DEFAULT)
    `uvm_field_int(enable_irq_nmi_seq,   UVM_DEFAULT)
    `uvm_field_int(enable_nested_irq, UVM_DEFAULT)
    `uvm_field_int(enable_debug_seq, UVM_DEFAULT)
    `uvm_field_int(disable_fetch_enable_seq, UVM_DEFAULT)
    `uvm_field_int(disable_cosim, UVM_DEFAULT)
    `uvm_field_int(max_interval, UVM_DEFAULT)
    `uvm_field_int(require_signature_addr, UVM_DEFAULT)
    `uvm_field_int(signature_addr, UVM_DEFAULT)
    `uvm_field_object(scrambling_key_cfg, UVM_DEFAULT)
  `uvm_object_utils_end

  function new(string name = "");
    super.new(name);
    void'($value$plusargs("enable_double_fault_detector=%0d", enable_double_fault_detector));
    void'($value$plusargs("is_double_fault_detected_fatal=%0d", is_double_fault_detected_fatal));
    void'($value$plusargs("is_timeout_s_fatal=%0d", is_timeout_s_fatal));
    void'($value$plusargs("enable_mem_intg_err=%0d", enable_mem_intg_err));
    void'($value$plusargs("spurious_response_pct=%0d", spurious_response_pct));
    void'($value$plusargs("enable_irq_single_seq=%0d", enable_irq_single_seq));
    void'($value$plusargs("enable_irq_multiple_seq=%0d", enable_irq_multiple_seq));
    void'($value$plusargs("enable_irq_nmi_seq=%0d", enable_irq_nmi_seq));
    void'($value$plusargs("enable_nested_irq=%0d", enable_nested_irq));
    void'($value$plusargs("cheriot_enable_on_write=%h", cheriot_enable_on_write));
    void'($value$plusargs("cheriot_disable_on_write=%h", cheriot_disable_on_write));
    void'($value$plusargs("irq_on_write=%h", irq_on_write));
    void'($value$plusargs("irq_on_write_delay=%0d", irq_on_write_delay));
    void'($value$plusargs("err_on_write=%h", err_on_write));
    void'($value$plusargs("enable_debug_seq=%0d", enable_debug_seq));
    void'($value$plusargs("disable_fetch_enable_seq=%0d", disable_fetch_enable_seq));
    void'($value$plusargs("disable_cosim=%0d", disable_cosim));
    void'($value$plusargs("max_interval=%0d", max_interval));
    void'($value$plusargs("require_signature_addr=%0d", require_signature_addr));
    void'($value$plusargs("signature_addr=%s", signature_addr_str));
    signature_addr = signature_addr_str.atohex();
    scrambling_key_cfg = scrambling_key_agent_cfg::type_id::create("scrambling_key_cfg");
  endfunction

endclass
