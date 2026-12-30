// Copyright lowRISC contributors.
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

module dii_fifo_tb;
  bit clk, reset_n, valid, ready, first, expanding, packet;
  logic out_valid, ack;
  logic [31:0] out_data;
  always #5 clk = ~clk;

  ibex_fetch_fifo #(.ResetAll(1)) dut (
    .clk_i(clk), .rst_ni(reset_n), .clear_i(1'b0), .busy_o(),
    .in_valid_i(valid), .in_addr_i('0), .in_rdata_i('0), .in_err_i(1'b0),
    .cheriot_force_uc_i(1'b0), .out_valid_o(out_valid), .out_ready_i(ready),
    .out_addr_o(), .out_rdata_o(out_data), .out_err_o(), .out_err_plus2_o()
  );

  localparam logic [31:0] Word = 32'h0000_b8ea;
`ifdef TESTRIG_LEGACY_FIFO
  assign dut.instr_rdata_dii = Word;
  assign ack = dut.instr_ack;
`else
  assign dut.dii_insn = Word;
  assign dut.dii_valid = packet;
  assign dut.dii_uop_first = first;
  assign dut.dii_expanding = expanding;
  assign ack = dut.dii_ack;
`endif

  initial begin
    repeat (2) @(negedge clk);
    reset_n = 1;
    valid = 1;
    packet = 1;
    first = 1;
    #1;
    if (out_valid !== 1 || out_data !== Word) $fatal(1, "no injected instruction");
    if (ack !== 1) $fatal(1, "first accepted micro-op did not consume its packet");
    @(negedge clk);
    valid = 0;
    first = 0;
    expanding = 1;
    ready = 1;
    #1;
    if (out_valid !== 1 || ack !== 0) $fatal(1, "duplicate ack during expansion");
    @(negedge clk);
    expanding = 0;
    #1;
    if (ack !== 0 || out_valid !== 0) $fatal(1, "consumed packet reappeared");
    packet = 0;
    @(negedge clk);
    packet = 1;
    valid = 1;
    #1;
    if (ack !== 1) $fatal(1, "next packet did not handshake");
    $display("PASS: first micro-op, duplicate suppression, next packet");
    $finish;
  end
endmodule
