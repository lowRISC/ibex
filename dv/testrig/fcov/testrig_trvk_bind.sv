// Copyright lowRISC contributors.
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
module testrig_trvk_bind;
  bind ibex_trvk core_ibex_trvk_fcov_if #(.RevBitmapSizeBytes(32'd1 << RevBitmapAddrWidth))
      u_trvk_fcov_bind (.*);
endmodule
