#!/usr/bin/env bash
# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
# Run from any directory with Xcelium on PATH. The two invalid samples must
# raise only RVFI_X. In all cases the subscriber must see the same four items.
set -euo pipefail
tests=$(cd "$(dirname "$0")" && pwd)
root=$(git -C "$tests" rev-parse --show-toplevel)
src=$root/dv/testrig/rvfi
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cd "$build"
printf '%s\n' '`include "dv_macros.svh"' '`include "ibex_rvfi_pkg.sv"' > package.sv
xrun -64bit -elaborate -uvm -uvmhome CDNS-1.2 -sv -timescale 1ns/1ps -top monitor_tb \
  "+incdir+$src" "$src/core_ibex_rvfi_if.sv" "+incdir+$root/vendor/lowrisc_ip/dv/sv/dv_utils" \
  package.sv "$tests/monitor_tb.sv"
for sample in 0 1 2 3; do
  expected=0
  if [[ $sample == 1 || $sample == 2 ]]; then expected=1; fi
  xrun -64bit -R -svseed 1218 -nokey "+sample=$sample" |& tee "case$sample.log"
  awk -v number="$sample" -v expected="$expected" '
    /\*(E|SE|F),/ { bad++ }
    /\[SAMPLES\] case=/ {
      sub(/^.*\[SAMPLES\] /, "")
      if ($0 == "case=" number " order/irq_only: 1/0 2/1 4/0 5/0") seen++
      else bad++
    }
    /^UVM_ERROR .*\[RVFI_X\] X\/Z on rvfi valid or ext_irq_valid$/ { caught++ }
    /^UVM_WARNING *: / { warnings++; if ($NF != 0) bad++ }
    /^UVM_ERROR *: / { errors++; if ($NF != expected) bad++ }
    /^UVM_FATAL *: / { fatals++; if ($NF != 0) bad++ }
    END {
      if (bad || seen != 1 || caught+0 != expected ||
          warnings != 1 || errors != 1 || fatals != 1) {
        print "Unexpected monitor outcome for case", number
        exit 1
      }
    }' "case$sample.log"
done
