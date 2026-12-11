#!/usr/bin/env bash
# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
set -eu
root=$(git -C "$(dirname "$0")" rev-parse --show-toplevel)
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
testrig=$root/dv/testrig
${CXX:-g++} -std=c++17 -O1 -pthread -I"$testrig/dpi" -I"$testrig/vendor/SocketPacketUtils" \
  -o "$build/transport_test" "$testrig/tests/transport_test.cc" "$testrig/dpi/testrig.cc"
timeout 60 "$build/transport_test" "${1:-$((20000 + RANDOM % 20000))}"
