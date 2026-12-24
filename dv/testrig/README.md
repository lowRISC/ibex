# Ibex TestRIG

QuickCheckVEngine generates instruction streams and checks the retirement packets returned by its RVFI-DII peers. Build the pinned generator from the Ibex root with GHC and Cabal installed. Run `cabal update` first if the local package index is empty.

```sh
make -C dv/testrig qcvengine test-qcvengine
```

The binary is `dv/testrig/build/bin/QCVEngine`. TestRIG-specific imports and their license files live in `dv/testrig/vendor/`. Use OpenTitan's `util/vendor.py` with the corresponding `.vendor.hjson` file to reproduce an import from its lock. Pass `--update` only when intentionally changing the pin.
