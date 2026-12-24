// Copyright lowRISC contributors.
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Feeds instruction packets from a TestRIG vengine (QuickCheckVEngine, run with
// --single-implementation) to the driver. Execution packets go back over the same socket from the
// agent as instructions retire; this sequence only adds the halt that closes each test.
//
// Plusargs:
//   +dii_port=<n>         TCP port to listen on (default 6000)
//   +dii_idle_polls=<n>   once packets have started, end after this many consecutive empty
//                         100 ms polls (default 50, i.e. 5 s of wall-clock silence)
class ibex_dii_socket_seq extends uvm_sequence #(ibex_dii_seq_item);
  `uvm_object_utils(ibex_dii_socket_seq)
  `uvm_declare_p_sequencer(ibex_dii_sequencer)

  int unsigned port       = 6000;
  int unsigned idle_polls = 50;

  int unsigned num_tests;
  int unsigned num_aborted;

  function new(string name = "ibex_dii_socket_seq");
    super.new(name);
  endfunction

  virtual task body();
    chandle    conn;
    bit        stream_begun;
    bit [31:0] dii_insn;
    bit [15:0] dii_time;
    bit [7:0]  dii_cmd;

    void'($value$plusargs("dii_port=%d", port));
    void'($value$plusargs("dii_idle_polls=%d", idle_polls));

    `uvm_info(`gfn, $sformatf("Waiting for a TestRIG connection on port %0d", port), UVM_LOW)
    conn = testrig_create(port);
    p_sequencer.testrig_conn = conn;

    forever begin
      int unsigned idle = 0;

      // Blocks for up to 100 ms of wall-clock time per poll; simulation time does not advance.
      while (!testrig_get_next_instruction(conn, dii_insn, dii_time, dii_cmd)) begin
        if (stream_begun && (++idle >= idle_polls)) begin
          `uvm_info(`gfn, $sformatf("No DII packet for %0d polls after %0d tests: stream ended",
                                    idle_polls, num_tests), UVM_LOW)
          return;
        end
      end
      stream_begun = 1'b1;

      req = ibex_dii_seq_item::type_id::create("req");
      start_item(req);
      if (!$cast(req.cmd, dii_cmd)) begin
        `uvm_fatal(`gfn, $sformatf("Unknown DII command 0x%02x (insn 0x%08x)", dii_cmd, dii_insn))
      end
      req.insn = dii_insn;
      finish_item(req);
      get_response(rsp);

      if (rsp.end_of_test) begin
        testrig_send_rvfi_halt(conn);
        num_tests++;
      end
      if (rsp.aborted) num_aborted++;
    end
  endtask : body
endclass : ibex_dii_socket_seq

// Xcelium negative control: the qualifier ignores MEIE in each copy of the core.
// Only interrupt qualification is perturbed. Both pin stimuli and the Sail MIP feed stay intact.
class ibex_dii_mask_external_seq extends ibex_dii_socket_seq;
  `uvm_object_utils(ibex_dii_mask_external_seq)
  `uvm_object_new

  virtual task body();
`ifdef UVM_HDL_NO_DPI
    `uvm_fatal(`gfn, "The RTL MEIE fault requires a simulator with UVM HDL access")
`else
    string paths[$];
    bit secure;
    bit released = 1'b1;
    ibex_pkg::irqs_t external_mask = '0;
    external_mask.irq_external = 1'b1;
    if (!uvm_config_db#(bit)::get(p_sequencer, "", "secure_ibex", secure)) begin
      `uvm_fatal(`gfn, "Missing SecureIbex configuration")
    end
    paths.push_back("core_ibex_testrig_tb_top.dut.u_ibex_top.u_ibex_core");
    if (secure) paths.push_back({"core_ibex_testrig_tb_top.dut.u_ibex_top.gen_lockstep.",
                                 "u_ibex_lockstep.u_shadow_core"});
    foreach (paths[i]) begin
      paths[i] = {paths[i], $sformatf(".cs_registers_i.u_mie_csr.rd_data_o[%0d]",
                                      $clog2(external_mask))};
      if (!uvm_hdl_force(paths[i], '0)) begin
        for (int j = 0; j < i; j++) void'(uvm_hdl_release(paths[j]));
        `uvm_fatal(`gfn, {"Could not mask MEIE at ", paths[i]})
      end
    end
    `uvm_info(`gfn, "+dii_irq_mask_external: RTL MEIE masked", UVM_NONE)
    super.body();
    foreach (paths[i]) begin
      if (!uvm_hdl_release(paths[i])) begin
        `uvm_error(`gfn, {"Could not release ", paths[i]})
        released = 1'b0;
      end
    end
    // The grader's completion marker: only once every forced path is released.
    if (released) `uvm_info(`gfn, "+dii_irq_mask_external: released", UVM_NONE)
`endif
  endtask
endclass
