// Copyright lowRISC contributors.
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Single-hart DMI host. Only one request is outstanding. The base test
// bounds the entire run, including waits for a program handshake.
class core_ibex_dm_test extends core_ibex_base_test;
  `uvm_component_utils(core_ibex_dm_test)
  `uvm_component_new

  virtual ibex_dm_dmi_if dmi;
  bit done;

  virtual function void build_phase(uvm_phase phase);
    super.build_phase(phase);
    if (!uvm_config_db#(virtual ibex_dm_dmi_if)::get(this, "", "dmi", dmi))
      `uvm_fatal(`gfn, "Build with IBEX_DM=1")
    timeout_in_cycles = 500000;
  endfunction

  task access(bit write, int unsigned addr, logic [31:0] data, output logic [31:0] result);
    @(dmi.cb);
    dmi.cb.addr <= addr;
    dmi.cb.op <= write ? 2 : 1;
    dmi.cb.wdata <= data;
    dmi.cb.req_valid <= 1;
    do @(dmi.cb); while (dmi.cb.req_ready !== 1);
    dmi.cb.req_valid <= 0;
    while (dmi.cb.resp_valid !== 1) @(dmi.cb);
    if (dmi.cb.status !== 0 || $isunknown(dmi.cb.rdata))
      `uvm_fatal(`gfn, $sformatf("Bad DMI response at %h", addr))
    result = dmi.cb.rdata;
  endtask

  task write_dmi(int unsigned addr, logic [31:0] data);
    logic [31:0] unused;
    access(1, addr, data, unused);
  endtask

  task poll_status(int unsigned index);
    logic [31:0] status;
    do access(0, 'h11, 0, status); while (!status[index]);
  endtask

  task command(logic [31:0] cmd, bit [2:0] expected = 0);
    logic [31:0] status;
    write_dmi('h17, cmd);
    do access(0, 'h16, 0, status); while (status[12]);
    if (status[10:8] != expected)
      `uvm_fatal(`gfn, $sformatf("Command %h returned abstractcs %h", cmd, status))
    if (expected != 0) write_dmi('h16, 'h700);
  endtask

  task read_reg(bit [15:0] regno, output logic [31:0] data);
    command({16'h0022, regno});  // Access Register, 32-bit transfer
    access(0, 4, 0, data);
  endtask

  task write_reg(bit [15:0] regno, logic [31:0] data);
    write_dmi(4, data);
    command({16'h0023, regno});
  endtask

  virtual task send_stimulus();
    logic [31:0] dcsr, value;
    bit cheriot;
    ibex_mem_intf_seq_item item;
    void'($value$plusargs("cheriot_enable=%d", cheriot));
    super.send_stimulus();
    write_dmi('h10, 1);  // dmactive
    for (int unsigned prv = (cheriot ? 3 : 0); prv < 4; ++prv) begin
      do item_collected_port.get(item);
      while (item.read_write != WRITE || item.addr != 32'h8008_0000);
      if (item.data !== prv) `uvm_fatal(`gfn, "Unexpected program phase")
      write_dmi('h10, 32'h8000_0001);
      poll_status(9);  // allhalted
      write_dmi('h10, 1);
      read_reg('h7b0, dcsr);
      if (dcsr[8:6] != 3 || dcsr[1:0] != 3) `uvm_fatal(`gfn, "Expected halt request in M")
      read_reg('h100b, value);
      if (value != 42) `uvm_fatal(`gfn, "Unexpected x11 at halt")

      // Exercise error recovery and the program buffer before resuming.
      if (cheriot) command('h0022_1010, 3);  // x16 is absent
      else command('h0032_1009, 2);          // RV32 has no 64-bit GPR
      write_dmi('h21, 'h0010_0073);          // ebreak
      write_dmi('h20, 0);                    // unimp
      command('h0024_0000, 3);              // program buffer exception
      write_dmi('h20, 'h0015_8593);          // addi a1, a1, 1
      command('h0024_0000);                 // postexec
      read_reg('h100b, value);
      if (value != 43) `uvm_fatal(`gfn, "Program buffer did not increment x11")

      write_reg('h7b0, {dcsr[31:2], prv[1:0]});
      read_reg('h7b0, value);
      if (!(value[1:0] inside {0, 3}) || (cheriot && value[1:0] != 3) ||
          (!cheriot && prv inside {0, 3} && value[1:0] != prv))
        `uvm_fatal(`gfn, $sformatf("dcsr.prv write %d read back %d", prv, value[1:0]))
      `uvm_info(`gfn, $sformatf("dcsr.prv write %d read back %d", prv, value[1:0]), UVM_LOW)
      // The program checks the actual privilege with ECALL after DRET.
      write_reg('h100c, 8 + value[1:0]);
      write_dmi('h10, 32'h4000_0001);
      poll_status(17);  // allresumeack
      write_dmi('h10, 1);
      poll_status(11);  // allrunning
    end
    done = 1;
  endtask

  virtual task wait_for_test_done();
    super.wait_for_test_done();
    if (!done) `uvm_fatal(`gfn, "Incomplete debug sequence")
  endtask
endclass
