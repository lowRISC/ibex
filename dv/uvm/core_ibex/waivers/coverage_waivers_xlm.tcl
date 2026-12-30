# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# Exclude standard primitives that are verified elsewhere
exclude -type "prim_lfsr"
exclude -type "prim_prince"

# IMC applies the exclusions below but reports *E,EREXCE for items with hits.
config refinement.warn_on_covered_exclusion -set false

# The secded primitives are verified in OpenTitan using FPV
exclude -type "prim_secded*"

# Exclude code coverage from aux code used for gathering functional coverage
exclude -type "core_ibex_fcov_if*" -metrics code:statement:fsm:assertion
exclude -type "core_ibex_pmp_fcov_if*" -metrics code:statement:fsm:assertion

# RVFI signals not present in real design so not relevant to coverage closure
exclude -type "ibex_top" -toggle "rvfi*"
config refinement.warn_on_covered_exclusion -set true
# hart_id_i and boot_addr_i are intended to be hard-wired inputs that do not
# toggle
exclude -type "ibex_top" -toggle "hart_id_i"
exclude -type "ibex_top" -toggle "boot_addr_i"
# The testbench ties both per-way RAM requests to RAM_1P_CFG_REQ_DEFAULT.
exclude -type "ibex_top" -toggle "ram_cfg_icache_tag_i*"
exclude -type "ibex_top" -toggle "ram_cfg_icache_data_i*"

set waiver_dir [file dirname [file normalize [info script]]]

# Waivers for code related to memory loading and obtaining scramble keys used by
# the testbench environment
load -refinement "$waiver_dir/aux_code.vRefine"
