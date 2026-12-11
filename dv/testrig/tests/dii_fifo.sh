#!/usr/bin/env bash
# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
set -eu
root=$(git -C "$(dirname "$0")" rev-parse --show-toplevel)
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
fifo=$root/rtl/ibex_fetch_fifo.sv
defines=(-DDII_SIM)
if [[ $# == 1 ]]; then
  git -C "$root" show "$1:rtl/ibex_fetch_fifo.sv" > "$build/ibex_fetch_fifo.sv"
  fifo=$build/ibex_fetch_fifo.sv
  defines+=(-DTESTRIG_LEGACY_FIFO)
fi
verilator --binary --timing --top-module dii_fifo_tb --Mdir "$build/obj" \
  "${defines[@]}" -I"$root/vendor/lowrisc_ip/ip/prim/rtl" \
  "$fifo" "$root/dv/testrig/tests/dii_fifo_tb.sv"
"$build/obj/Vdii_fifo_tb"
