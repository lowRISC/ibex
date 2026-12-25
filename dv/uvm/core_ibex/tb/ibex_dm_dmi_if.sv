// Copyright lowRISC contributors.
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

interface ibex_dm_dmi_if(input logic clk);
  logic req_valid = 0;
  logic req_ready, resp_valid;
  logic [31:0] addr, wdata, rdata;
  logic [1:0] op, status;

  clocking cb @(posedge clk);
    output req_valid, addr, wdata, op;
    input req_ready, resp_valid, rdata, status;
  endclocking
endinterface
