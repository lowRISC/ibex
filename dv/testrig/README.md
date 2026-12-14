# Ibex TestRIG

QuickCheckVEngine generates instruction streams and checks the retirement packets returned by its RVFI-DII peers. Build the pinned generator from the Ibex root with GHC and Cabal installed. Run `cabal update` first if the local package index is empty.

```sh
make -C dv/testrig qcvengine test-qcvengine
```

The binary is `dv/testrig/build/bin/QCVEngine`. TestRIG-specific imports and their license files live in `dv/testrig/vendor/`. Use OpenTitan's `util/vendor.py` with the corresponding `.vendor.hjson` file to reproduce an import from its lock. Pass `--update` only when intentionally changing the pin.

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
testrig_cheriot` runs 100 cases per included generator. `testrig_riscv_corrupt_rd`
checks that the first scoreboard mismatch follows the requested modification at the same PC.

Use `testrig_riscv_irq_two_pending` or `testrig_cheriot_irq_two_pending` to exercise external-over-timer priority. The corresponding `irqmask_external` target uses Xcelium to mask MEIE in the RTL for one replay. Both Sail models still receive the original DII interrupt inputs. The control checks the handler’s cause against Sail and checks that the sequence released the mask.
