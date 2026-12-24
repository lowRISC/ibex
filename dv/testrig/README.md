# Ibex TestRIG

QuickCheckVEngine generates instruction streams and checks the retirement packets returned by its RVFI-DII peers. Build the pinned generator from the Ibex root with GHC and Cabal installed. Run `cabal update` first if the local package index is empty.

```sh
make -C dv/testrig qcvengine test-qcvengine
```

The binary is `dv/testrig/build/bin/QCVEngine`. The build stores a hash of the vendored source next to it, and runs refuse a binary whose hash does not match. TestRIG-specific imports and their license files live in `dv/testrig/vendor/`. Use OpenTitan's `util/vendor.py` with the corresponding `.vendor.hjson` file to reproduce an import from its lock. Pass `--update` only when intentionally changing the pin.

## Running the RTL bench

The Xcelium target links the RISC-V and CHERIoT Sail DPI bridges in `models/`. Supply the corresponding RVFI-DII model source trees with their generated C and a Sail 0.19.1 runtime directory, then build the bridges in place. The RISC-V bridge checks its model-source fingerprint. The CHERIoT bridge expects the Ibex platform CSRs. Both bridges are needed for the simulator image. The default source layout is the three directories `riscv-sail-model`, `cheriot-sail-model` and `sail-0.19.1-runtime` under `build/sail-inputs/`. With that layout, run `make -C dv/testrig sail-libs`. The build needs a C and C++ compiler, pkg-config and development headers for GMP and zlib. The default core configuration is `opentitan` in Ibex’s `ibex_configs.yaml`.

```sh
make -C dv/testrig sail-libs RISCV_SAIL_DIR=/path/to/riscv-sail-model \
    CHERIOT_SAIL_DIR=/path/to/cheriot-sail-model SAIL_LIB_DIR=/path/to/sail-runtime
make -C dv/testrig build-xlm
make -C dv/testrig run-xlm FLAVOUR=cheriot PORT=6000
```

With the simulator waiting, run the generator in a second terminal:

```sh
make -C dv/testrig vengine FLAVOUR=cheriot PORT=6000 N=20
```

Use the same port and flavour for both processes. Choose `FLAVOUR=riscv` for the RISC-V scoreboard. The in-bench scoreboard compares retired instructions with Sail. Check its final comparison count and mismatch count along with the UVM error and fatal counts. Xcelium coverage is enabled by default.

For Verilator, set `UVM_HOME` to the source directory of the Verilator-compatible UVM library, then use `build-vlt` and `run-vlt` in place of the Xcelium targets. Use the same generator command. The Verilator script builds the UVM bench with assertions.

The verification plan is in `testrig_testplan.hjson`. To replay a saved instruction stream, pass `TRACE=/path/to/file.S` to `vengine`. The files in `reproducers/` are individual directed streams.

For a single checked replay on Linux, build the simulator and generator, then run
`make -C dv/testrig replay FLAVOUR=riscv TRACE=reproducers/dii_cmv_hint.S`.
Use `SIM=vlt` to select Verilator. The command starts both processes, waits for the listening
socket with `ss`, and checks the simulator's retirement and UVM summaries. Each run has its own
directory under `build/`. `PORT` and `TIMEOUT` select the port and wall-clock limit in seconds.

With the DVSim Python package installed, `make -s -C dv/testrig testplan` renders the HJSON plan.
To exercise a single generator, use `make -C dv/testrig replay FLAVOUR=cheriot GENERATOR=interrupt N=100`.
Use `PLUSARGS` for the scoreboard checks listed in the plan. Directed traces and runs with fewer
than 100 cases per generator do not satisfy the full-stream testpoints.


Every test name in the HJSON plan is a Make target. For example, `make -C dv/testrig
testrig_cheriot` runs 100 cases per included generator. The controls show that each check can
fail. `testrig_riscv_corrupt_rd` corrupts the first register write of a fixed stream on the RTL
side and requires the first mismatch at that retirement and PC, and no other error. The `intg`
targets flip one bus-integrity bit and require the major bus alert. The `xtrap` targets drive X
on one retirement's trap bit and require the RVFI monitor's unknown-value error. The simulator's
standard error goes to `sim.err` next to `sim.log`, so that model output cannot split a report
line. `python3 run_pair_test.py` checks the grader on recorded logs.

Three checks run without the generator. `tests/transport.sh` builds the socket transport with
a local client: a split packet, a reader slower than the core, and a disconnect inside a packet.
`tests/dii_fifo.sh` and `tests/dii_icache.sh` drive the Zcmp packet handshake of the fetch FIFO
and the instruction cache in Verilator. `testrig_riscv_zcmp` replays a Zcmp stream through the whole
core; Zcmp is illegal in CHERIoT mode.

## How one instruction flows

1. The generator sends a packet over the socket. `ibex_dii_socket_seq` turns it into a sequence
   item: an instruction, an interrupt request, an interrupt barrier or the end of a test.
2. `ibex_dii_driver` offers the instruction word at the fetch output until the core takes it
   (`dii_ack`), then hands the word to the scoreboard. It offers the next word only after this one
   has retired or trapped, so a redirect never flushes a word already taken.
3. `ibex_rvfi_monitor` reads the retirement from RVFI. It reports an X or Z in any compared field
   before converting the record to its two-state item.
4. The agent sends the record back to the generator as the reply to that packet. A Zcmp
   instruction retires as several micro-ops but gets one reply, from its last micro-op or the one
   that traps.
5. The scoreboard steps Sail with the injected word and compares the record with Sail's result.

The generator opens each run with an empty test, which the driver answers without a reset. At the
end of each test the driver injects one probe `nop`, so a trap or `mret` in the last instruction
has a successor whose PC is checked. The probe's record is not sent to the generator. An interrupt
barrier is a filler `nop` after which the interrupt lines are released.

## What the scoreboard compares

For every retirement the scoreboard steps Sail with the word the driver injected and compares
the trap, the next PC (for a trap or `mret`, the PC of the next retirement), the destination
register and its capability, the memory access with its enabled bytes and tags, interrupt entry
and vector, and the privilege. A word that never retires, or a retirement without an injected
word, is a mismatch.

Neither Sail model implements Zcmp. For `cm.push`, `cm.pop` and `cm.mv*` the model executes the
core's own micro-ops, so each micro-op's register, memory and trap results are checked, and the
injected word is consumed by the last micro-op or by one that traps. The expansion itself is
checked by the standard Ibex UVM bench (`zcmp_push_pop_mv` and riscv-dv against Spike).

Neither model counts cycles or events. Each step copies `mcycle` and the event counters from
the retirement's RVFI record into the model, and register reads of counter CSRs are not
compared. Counter values are therefore not checked here; counter enables, inhibits and access
rights are.

The core's major internal alert must rise in a CHERIoT test exactly when Sail takes a trap while
MTCC is untagged, the core's documented fatal condition. A minor or bus alert fails the run.

Use `testrig_riscv_irq_two_pending` or `testrig_cheriot_irq_two_pending` to exercise external-over-timer priority. The corresponding `irqmask_external` target uses Xcelium to mask MEIE in the RTL for one replay. Both Sail models still receive the original DII interrupt inputs. The control checks the handler’s cause against Sail and checks that the sequence released the mask.
