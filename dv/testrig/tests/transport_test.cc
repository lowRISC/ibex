// Copyright lowRISC contributors.
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// The TestRIG socket transport against a split packet, a slow reader and a
// disconnect.
#include <arpa/inet.h>
#include <netinet/in.h>
#include <sys/socket.h>
#include <sys/time.h>
#include <unistd.h>

#include <cstdio>
#include <cstdlib>
#include <cstring>

#include "testrig.hh"

using namespace TestRIG;

static int failures = 0;

static void check(bool ok, const char *what) {
  std::printf("%s: %s\n", ok ? "PASS" : "FAIL", what);
  failures += !ok;
}

static int connect_client(int port) {
  sockaddr_in addr{};
  addr.sin_family = AF_INET;
  addr.sin_port = htons(port);
  addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
  for (int i = 0; i < 500; i++) {
    int fd = socket(AF_INET, SOCK_STREAM, 0);
    if (connect(fd, reinterpret_cast<sockaddr *>(&addr), sizeof(addr)) == 0) {
      timeval tv{2, 0};
      setsockopt(fd, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof(tv));
      return fd;
    }
    close(fd);
    usleep(10000);
  }
  std::printf("FAIL: no connection on port %d\n", port);
  std::exit(1);
}

static RVFI_DII_Instruction_Packet insn(std::uint32_t word) {
  RVFI_DII_Instruction_Packet pkt{};
  pkt.dii_insn = word;
  return pkt;
}

int main(int argc, char **argv) {
  if (argc != 2) {
    std::fprintf(stderr, "usage: %s <port>\n", argv[0]);
    return 2;
  }
  int port = std::atoi(argv[1]);
  unsetenv("RVFI_DII_PORT");
  // Never destroyed: its threads run until the process exits.
  Connection *conn = new Connection(port);
  RVFI_DII_Instruction_Packet got;

  int fd = connect_client(port);
  RVFI_DII_Instruction_Packet pkt = insn(0x00000013);
  write(fd, &pkt, 3);
  usleep(50000);
  write(fd, reinterpret_cast<char *>(&pkt) + 3, sizeof(pkt) - 3);
  check(conn->get_next_instruction(got, 2000) && got.dii_insn == 0x00000013,
        "a packet split over two writes arrives whole");

  // More retirements than the socket buffers hold, read only after a pause.
  const unsigned n = 200000;
  for (unsigned i = 0; i < n; i++) {
    RVFI_DII_Execution_Packet exec{};
    exec.rvfi_order = i;
    conn->put_execution(exec);
  }
  usleep(200000);
  unsigned in_order = 0;
  RVFI_DII_Execution_Packet exec;
  for (; in_order < n; in_order++) {
    std::size_t have = 0;
    while (have < sizeof(exec)) {
      ssize_t r =
          read(fd, reinterpret_cast<char *>(&exec) + have, sizeof(exec) - have);
      if (r <= 0)
        break;
      have += r;
    }
    if (have < sizeof(exec) || exec.rvfi_order != in_order)
      break;
  }
  check(in_order == n, "a slow reader receives every retirement in order");

  // A disconnect inside a packet: that packet is dropped and the next
  // connection is served.
  pkt = insn(0x11111111);
  write(fd, &pkt, 4);
  usleep(50000);
  close(fd);
  fd = connect_client(port);
  pkt = insn(0x00100093);
  write(fd, &pkt, sizeof(pkt));
  bool served = conn->get_next_instruction(got, 2000);
  check(served,
        "the next connection is served after a disconnect inside a packet");
  check(served && got.dii_insn == 0x00100093,
        "no bytes of the dropped packet remain");
  check(!conn->get_next_instruction(got, 200), "nothing else is queued");

  std::fflush(stdout);
  _exit(failures ? 1 : 0);
}
