// Copyright lowRISC contributors.
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

/**
 * Covergroups that are dependent on run-time parameters that may be available
 * only in build_phase can be defined here
 * Covergroups may also be wrapped inside helper classes if needed.
 */

class ibex_icache_env_cov extends dv_base_env_cov #(.CFG_T (ibex_icache_env_cfg));

  `uvm_component_utils(ibex_icache_env_cov)

  // the base class provides the following handles for use:
  // ibex_icache_env_cfg: cfg

  // One sample per line with enabled memory grants on both sides of an invalidate pulse.
  covergroup inval_refetch_cg with function sample(bit inval_while_busy, bit first_grant);
    cp_inval_while_busy: coverpoint inval_while_busy;
    cp_first_grant: coverpoint first_grant;
    inval_refetch_cross: cross cp_inval_while_busy, cp_first_grant;
  endgroup

  function new(string name, uvm_component parent);
    super.new(name, parent);
    inval_refetch_cg = new();
  endfunction : new

  virtual task run_phase(uvm_phase phase);
    virtual ibex_icache_core_if core = cfg.core_agent_cfg.vif;
    virtual ibex_icache_mem_if mem = cfg.mem_agent_cfg.vif;
    ibex_icache_grant_history history = new();
    bit was_busy, first_grant;

    // Both agents drive on the falling edge of the same clock. Sample their
    // pins together, independently of the order in which the two FIFOs drain.
    forever begin
      @(posedge core.clk or negedge core.rst_n);
      if (core.rst_n !== 1'b1) begin
        history.reset();
      end else if (history.observe(core.invalidate, core.busy, core.enable,
                                   mem.req, mem.gnt, mem.addr, was_busy, first_grant)) begin
        inval_refetch_cg.sample(was_busy, first_grant);
      end
    end
  endtask

endclass
