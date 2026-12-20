// Copyright lowRISC contributors.
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Track enabled memory grants in the two intervals adjacent to an invalidate pulse.
// A repeated line address says nothing about residency or a completed fill.
class ibex_icache_grant_history;
  local bit current[bit [31:0]];
  local bit previous[bit [31:0]];
  local bit in_pulse;
  local bit busy_at_start;
  local bit seen_grant;

  function void reset();
    current.delete();
    previous.delete();
    in_pulse = 0;
    busy_at_start = 0;
    seen_grant = 0;
  endfunction

  // Return true once per repeated line. Exclude every cycle of the pulse from
  // both intervals, even if the memory request was already awaiting a grant.
  function bit observe(logic invalidate, logic busy, logic enable, logic req, logic gnt,
                       logic [31:0] addr, output bit was_busy, output bit first_grant);
    bit [31:0] line;
    if ($isunknown(invalidate)) begin
      reset();
      return 0;
    end
    if (invalidate) begin
      if (!in_pulse) begin
        if ($isunknown(busy)) previous.delete();
        else previous = current;
        current.delete();
        busy_at_start = busy;
        seen_grant = 0;
      end
      in_pulse = 1;
      return 0;
    end
    in_pulse = 0;

    if (!(enable && req && gnt)) return 0;
    if ($isunknown({enable, req, gnt, addr})) begin
      // Neither line identity nor first-grant status can be inferred reliably.
      reset();
      return 0;
    end
    line = addr >> ibex_pkg::IC_LINE_W;
    current[line] = 1;
    was_busy = busy_at_start;
    first_grant = !seen_grant;
    seen_grant = 1;
    if (!previous.exists(line)) return 0;
    previous.delete(line);
    return 1;
  endfunction
endclass
