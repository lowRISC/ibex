// Copyright lowRISC contributors.
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Route each core port to either its memory agent or the shared DM port.
// Drain older requests on the same port before accepting a DM request.
// The DM responds in one cycle. Alternate priority on consecutive grants.
module ibex_dm_obi_mux #(
  parameter logic [31:0] Base,
  parameter logic [31:0] Mask
) (
  input logic clk, rst_n, cheriot,
  ibex_dm_dmi_if dmi,
  ibex_mem_intf instr, data, imem, dmem,
  output logic debug_req
);
  logic sel_i, sel_d, grant_i, grant_d, rsp_i, rsp_d, prefer_d;
  logic [3:0] pending_i, pending_d;
  logic [31:0] rdata;
  logic [38:0] encoded;
  logic error;

  assign sel_i = (instr.addr & ~Mask) == Base;
  assign sel_d = (data.addr & ~Mask) == Base;
  assign imem.request = instr.request && !sel_i;
  assign imem.addr = instr.addr;
  assign dmem.request = data.request && !sel_d;
  assign dmem.addr = data.addr;
  assign dmem.we = data.we;
  assign dmem.be = data.be;
  assign dmem.wdata = data.wdata;
  assign dmem.wintg = data.wintg;

  wire want_i = instr.request && sel_i && pending_i == 0;
  wire want_d = data.request && sel_d && pending_d == 0;
  assign grant_i = want_i && (!want_d || !prefer_d);
  assign grant_d = want_d && (!want_i || prefer_d);

  always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
      pending_i <= 0;
      pending_d <= 0;
      prefer_d <= 1;
      rsp_i <= 0;
      rsp_d <= 0;
    end else begin
      pending_i <= pending_i + 4'(imem.request && imem.grant) - 4'(imem.rvalid);
      pending_d <= pending_d + 4'(dmem.request && dmem.grant) - 4'(dmem.rvalid);
      if (grant_i || grant_d) prefer_d <= grant_i;
      rsp_i <= grant_i;
      rsp_d <= grant_d;
      assert (!(rsp_i && imem.rvalid || rsp_d && dmem.rvalid));
    end
  end

  assign encoded = prim_secded_pkg::prim_secded_inv_39_32_enc(rdata);
  assign instr.grant = sel_i ? grant_i : imem.grant;
  assign instr.rvalid = rsp_i || imem.rvalid;
  assign instr.rdata = rsp_i ? rdata : imem.rdata;
  assign instr.rintg = rsp_i ? encoded[38:32] : imem.rintg;
  assign instr.error = rsp_i ? error : imem.error;
  assign data.grant = sel_d ? grant_d : dmem.grant;
  assign data.rvalid = rsp_d || dmem.rvalid;
  assign data.rdata = rsp_d ? rdata : dmem.rdata;
  assign data.rintg = rsp_d ? encoded[38:32] : dmem.rintg;
  assign data.error = rsp_d ? error : dmem.error;

  // One hart with two scratch registers and two data words at offset 0x380.
  // The DMI host uses abstract commands only, leaving the system bus idle.
  dm_top #(.NrHarts(1), .BusWidth(32), .DmBaseAddress(Base)) u_dm (
    .clk_i(clk), .rst_ni(rst_n), .testmode_i(1'b0), .next_dm_addr_i('0),
    .cheriot_enable_i(cheriot ? prim_mubi_pkg::MuBi4True : prim_mubi_pkg::MuBi4False),
    .ndmreset_o(), .ndmreset_ack_i(1'b0), .dmactive_o(), .debug_req_o(debug_req),
    .unavailable_i(1'b0), .hartinfo_i(32'h0021_2380),
    .slave_req_i(grant_i || grant_d), .slave_we_i(grant_d && data.we),
    .slave_addr_i(grant_d ? data.addr : instr.addr), .slave_be_i(grant_d ? data.be : 4'hf),
    .slave_wdata_i(data.wdata), .slave_rdata_o(rdata), .slave_err_o(error),
    .master_req_o(), .master_add_o(), .master_we_o(), .master_wdata_o(), .master_be_o(),
    .master_gnt_i(1'b0), .master_r_valid_i(1'b0), .master_r_err_i(1'b0),
    .master_r_other_err_i(1'b0), .master_r_rdata_i('0),
    .dmi_rst_ni(rst_n), .dmi_req_valid_i(dmi.req_valid), .dmi_req_ready_o(dmi.req_ready),
    .dmi_req_i({dmi.addr, dmi.op, dmi.wdata}), .dmi_resp_valid_o(dmi.resp_valid),
    .dmi_resp_ready_i(1'b1), .dmi_resp_o({dmi.rdata, dmi.status})
  );
endmodule
