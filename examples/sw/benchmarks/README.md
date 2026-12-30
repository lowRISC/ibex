# Benchmarks

This directory contains benchmarks that can be run on Ibex simple system.
Benchmarks may rely on code external to this directory (e.g. it may be found in
`vendor/`) see the specific benchmark information below for details on how to
build and run each benchmark and where benchmark code is located.

## Building Simulation

All of these benchmarks run on Simple System. A Verilator simulation suitable
for running them can be built with:

```shell
fusesoc --cores-root=. run --target=sim --setup --build lowrisc:ibex:ibex_simple_system `./util/ibex_config.py maxperf-pmp-bmfull fusesoc_opts`
```

This will build a simulation of Ibex in the 'maxperf-pmp-bmfull' configuration.
It is one of several pre-defined ibex configurations, others can be used.
These are specified in the `ibex_configs.yaml` file.

You can also test how the instruction cache affects performance.
To see this effect you must specify a delay on the instruction accesses because with single-cycle RAM access an instruction cache does not help.

```shell
fusesoc --cores-root=. run --target=sim --setup --build lowrisc:ibex:ibex_simple_system `./util/ibex_config.py maxperf-pmp-bmfull-icache fusesoc_opts` --INSTR_CYCLE_DELAY=5
```

See examples/simple_system/README.md for full details.

## CoreMark

CoreMark (https://www.eembc.org/coremark/ https://github.com/eembc/coremark) is
an industry standard benchmark with results available for a wide variety of
systems.

The CoreMark source is vendored into the Ibex repository at
`vendor/eembc_coremark`. Support structure and a makefile to build CoreMark for
running on simple system is found in `examples/sw/benchmarks/coremark`.

To build CoreMark:

```shell
make -C ./examples/sw/benchmarks/coremark/
```

This uses Clang from the LLVM-based [lowRISC toolchain](https://github.com/lowRISC/lowrisc-toolchains/releases).
As that toolchain has no C standard library or compiler runtime, CoreMark reports its results without floating point.

To run CoreMark (after building a suitable simulator binary, see above):

```shell
build/lowrisc_ibex_ibex_simple_system_0/sim-verilator/Vibex_simple_system --meminit=ram,examples/sw/benchmarks/coremark/coremark.elf
```

The simulator outputs the performance counter values observed for the benchmark
(the counts do not include anything from pre or post benchmark loops).

CoreMark should output (to `ibex_simple_system.log`) something like the
following:

```
2K performance run parameters for coremark.
CoreMark Size    : 666
Total ticks      : 2932756
Total time (secs): 5
Iterations/Sec   : 2
Iterations       : 10
Compiler version : Clang
Compiler flags   :
Memory location  : STACK
seedcrc          : 0xe9f5
[0]crclist       : 0xe714
[0]crcmatrix     : 0x1fd7
[0]crcstate      : 0x8e3a
[0]crcfinal      : 0xfcaf
Correct operation validated. See README.md for run and reporting rules.
```

### Choice of ISA string

Different ISAs (to choose different RISC-V ISA extensions) can be selected by
passing the desired ISA string into `RV_ISA` when invoking make.

```shell
make -C ./examples/sw/benchmarks/coremark clean
make -C ./examples/sw/benchmarks/coremark RV_ISA=rv32imc
```

This will build CoreMark using the 'C' extension (compressed instructions).

When changing `RV_ISA`, you must clean out any old build with `make clean` and
rebuild.

The following ISA strings give the best performance for the Ibex configurations
listed in the README:

| Config               | Best ISA                         |
|----------------------|----------------------------------|
| "small"              | rv32im                           |
| "maxperf"            | rv32im                           |
| "maxperf-pmp-bmfull" | rv32im_zba_zbb_zbc_zbs_zbkb_zbkx |

These are the results with the lowRISC toolchain `20260913-1` (Clang 22).
Code size is the size of CoreMark's own functions (those in `core_*.c`, as
listed by `llvm-nm --print-size -l`), without the platform support, `printf`
and startup code.

| Config               | ISA                                        | CoreMark/MHz | Code size (bytes) |
|----------------------|--------------------------------------------|--------------|-------------------|
| "small"              | rv32im                                     | 2.63         | 19308             |
| "small"              | rv32imc                                    | 2.59         | 14198             |
| "maxperf"            | rv32im                                     | 3.41         | 19308             |
| "maxperf"            | rv32imc                                    | 3.37         | 14198             |
| "maxperf"            | rv32imc_zcb_zcmp                           | 3.35         | 13072             |
| "maxperf-pmp-bmfull" | rv32im_zba_zbb_zbc_zbs_zbkb_zbkx           | 3.47         | 19020             |
| "maxperf-pmp-bmfull" | rv32imc_zba_zbb_zbc_zbs_zbkb_zbkx          | 3.41         | 14018             |
| "maxperf-pmp-bmfull" | rv32imc_zba_zbb_zbc_zbs_zbkb_zbkx_zcb_zcmp | 3.42         | 12888             |

Zcb and Zcmp give the smallest code, B the highest performance.

### CoreMark score

A CoreMark score is given as the number of iterations executed per second. The
CoreMark binary is hard-coded to execute 10 iterations (see
`examples/sw/benchmarks/coremark/Makefile` if you wish to alter this).  To obtain
a useful CoreMark score from the simulation you need to choose a clock speed the
Ibex implementation you are interested in would run at, e.g. 100 MHz, taking
the above example:

* 10 iterations take 2932756 clock cycles
* So at 100 MHz Ibex would execute (100 * 10^6) / (2932756 / 10) = 341.0
  Iterations in 1 second.
* CoreMark (at 100 MHz) is 341.0

CoreMark/MHz is often used instead of a raw CoreMark score. The example above
gives a CoreMark/MHz of 3.41 (341.0 / 100 rounded to 2 decimal places).

To directly produce CoreMark/MHz from the number of iterations (I) and total
ticks (T) use the follow formula:

```
CoreMark/MHz = (10 ^ 6) * I / T
```

Note that `core_main.c` from CoreMark has had a minor modification to prevent it
from reporting an error if it executes for less than 10 seconds. This violates
the run reporting rules (though does not effect benchmark execution). It is
trivial to restore `core_main.c` to the version supplied by EEMBC in the
CoreMark repository if an official result is desired.
