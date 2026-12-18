// Copyright lowRISC contributors.
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// The DII_SIM hook of ibex_icache, driven like dii_fifo_tb: a fetch with the cache disabled
// from a memory that always grants, then the packet handshake of a Zcmp expansion.
module dii_icache_tb import ibex_pkg::*;;
  bit clk, reset_n, req, branch, ready, first, expanding, packet;
  logic valid, ack, instr_req, rvalid_q;
  logic [31:0] rdata;
  logic [IC_TAG_SIZE-1:0]  tag_rdata  [IC_NUM_WAYS];
  logic [IC_LINE_SIZE-1:0] data_rdata [IC_NUM_WAYS];
  always #5 clk = ~clk;

  assign tag_rdata  = '{default: '0};
  assign data_rdata = '{default: '0};
  always_ff @(posedge clk) rvalid_q <= reset_n && instr_req;

  ibex_icache #(.ResetAll(1)) dut (
    .clk_i(clk), .rst_ni(reset_n), .req_i(req), .branch_i(branch), .addr_i('0),
    .ready_i(ready), .valid_o(valid), .rdata_o(rdata), .addr_o(), .err_o(), .err_plus2_o(),
    .instr_req_o(instr_req), .instr_gnt_i(instr_req), .instr_addr_o(), .instr_rdata_i('0),
    .instr_err_i(1'b0), .instr_rvalid_i(rvalid_q),
    .ic_tag_req_o(), .ic_tag_write_o(), .ic_tag_addr_o(), .ic_tag_wdata_o(),
    .ic_tag_rdata_i(tag_rdata), .ic_data_req_o(), .ic_data_write_o(), .ic_data_addr_o(),
    .ic_data_wdata_o(), .ic_data_rdata_i(data_rdata), .ic_scr_key_valid_i(1'b1),
    .ic_scr_key_req_o(), .icache_enable_i(1'b0), .icache_inval_i(1'b0), .busy_o(),
    .ecc_error_o()
  );

  localparam logic [31:0] Word = 32'h0000_b8ea;
  assign dut.dii_insn = Word;
  assign dut.dii_valid = packet;
  assign dut.dii_uop_first = first;
  assign dut.dii_expanding = expanding;
  assign ack = dut.dii_ack;

  initial begin
    repeat (2) @(negedge clk);
    reset_n = 1;
    req = 1;
    branch = 1;
    packet = 1;
    @(negedge clk);
    branch = 0;
    for (int i = 0; i < 1000 && valid !== 1; i++) @(negedge clk);
    if (valid !== 1 || rdata !== Word) $fatal(1, "no injected instruction");
    if (ack !== 0) $fatal(1, "packet consumed before the core took it");
    first = 1;
    #1;
    if (ack !== 1) $fatal(1, "first accepted micro-op did not consume its packet");
    @(negedge clk);
    first = 0;
    expanding = 1;
    ready = 1;
    #1;
    if (valid !== 1 || ack !== 0) $fatal(1, "duplicate ack during expansion");
    @(negedge clk);
    expanding = 0;
    #1;
    if (ack !== 0 || valid !== 0) $fatal(1, "consumed packet reappeared");
    packet = 0;
    @(negedge clk);
    packet = 1;
    #1;
    if (valid !== 1 || ack !== 1) $fatal(1, "next packet did not handshake");
    $display("PASS: first micro-op, duplicate suppression, next packet");
    $finish;
  end
endmodule
