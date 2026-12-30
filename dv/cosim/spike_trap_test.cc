// Copyright lowRISC contributors.
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Exercise the same per-instruction contract used by the RVFI scoreboard.
// Each case ends at the instruction under test. No later PC mismatch can
// turn a missed trap disagreement into a passing test.
#include <iostream>

#include "spike_cosim.h"

namespace {
constexpr uint32_t kPc = 0x80000080;

struct Case {
  const char *name;
  uint32_t insn;
  bool trap;
  unsigned rd;
  unsigned value;
  unsigned retired;
  const char *error;
  const char *second_error = nullptr;
};

bool run(const Case &test) {
  SpikeCosim iss("rv32imc", kPc, 0x80000001, "", true, true, 16, 0, 2,
                 0x1a110000, 0x1a110fff);
  iss.add_memory(0x80000000, 65536);
  uint8_t data[4];
  for (unsigned i = 0; i < sizeof data; ++i) {
    data[i] = test.insn >> (8 * i);
  }
  if (!iss.backdoor_write_mem(kPc, sizeof data, data)) {
    std::cerr << "Failed to load " << test.name << '\n';
    return false;
  }
  bool ok = iss.step(test.rd, test.value, kPc, test.trap, false);
  const auto &errors = iss.get_errors();
  bool expected = ok && errors.empty();
  if (test.error) {
    expected = !ok && errors.size() == (test.second_error ? 2u : 1u) &&
               errors.front().find(test.error) != std::string::npos;
    if (expected && test.second_error) {
      expected = errors.back().find(test.second_error) != std::string::npos;
    }
  }
  expected &= iss.get_insn_cnt() == test.retired;
  std::cout << (expected ? "PASS " : "FAIL ") << test.name << " accepted=" << ok
            << " retired=" << iss.get_insn_cnt() << '\n';
  for (const auto &error : errors)
    std::cout << error << '\n';
  return expected;
}
}  // namespace

int main() {
  constexpr uint32_t kNop = 0x00000013;
  constexpr uint32_t kCompressedNop = 0x00010001;
  constexpr uint32_t kAddiX1 = 0x00100093;
  constexpr uint32_t kEcall = 0x00000073;
  constexpr const char *extra = "Unexpected synchronous trap at PC 0x80000080";
  const Case cases[] = {
      {"nop", kNop, false, 0, 0, 1, nullptr},
      {"c.nop", kCompressedNop, false, 0, 0, 1, nullptr},
      {"addi", kAddiX1, false, 1, 1, 1, nullptr},
      {"ecall", kEcall, true, 0, 0, 0, nullptr},
      {"nop extra trap", kNop, true, 0, 0, 0, extra},
      {"c.nop extra trap", kCompressedNop, true, 0, 0, 0, extra},
      {"addi extra trap", kAddiX1, true, 1, 1, 0, extra},
      {"addi missing write and extra trap", kAddiX1, true, 0, 0, 0, extra,
       "DUT didn't write to register x1"},
      {"ecall missing trap", kEcall, false, 0, 0, 0,
       "Synchronous trap was expected"},
      {"ecall wrote x1", kEcall, true, 1, 1, 0, "DUT wrote to register: x1"},
  };
  bool ok = true;
  for (const auto &test : cases)
    ok &= run(test);
  return ok ? 0 : 1;
}
