#!/usr/bin/env bash
# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
set -eu
root=$(git -C "$(dirname "$0")" rev-parse --show-toplevel)
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
prim=$root/vendor/lowrisc_ip/ip/prim/rtl
verilator --binary --timing -Wno-fatal --top-module dii_icache_tb --Mdir "$build/obj" \
  -DDII_SIM -I"$prim" "$root/rtl/ibex_pkg.sv" "$prim"/prim_secded_inv_{28_22,39_32}_{enc,dec}.sv \
  "$root/rtl/ibex_icache.sv" "$root/dv/testrig/tests/dii_icache_tb.sv"
"$build/obj/Vdii_icache_tb"
