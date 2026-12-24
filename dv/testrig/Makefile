# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

.DEFAULT_GOAL := help
BUILD_DIR := $(abspath build)
QCV_SOURCE := vendor/lowrisc_quickcheckvengine
QCV_BUILD := $(BUILD_DIR)/cabal
QCVENGINE ?= $(BUILD_DIR)/bin/QCVEngine
# Hash of the vendored generator source; the build stores it next to the binary.
QCV_HASH = $(shell cd $(QCV_SOURCE) && find . -type f | LC_ALL=C sort | xargs sha256sum | sha256sum | cut -c1-64)

.PHONY: help qcvengine test-qcvengine check-qcvengine
help:
	@echo "qcvengine        Build the pinned instruction generator"
	@echo "test-qcvengine   Run its codec tests"

qcvengine:
	cd $(QCV_SOURCE) && cabal build --builddir="$(QCV_BUILD)" exe:QCVEngine
	mkdir -p "$(dir $(QCVENGINE))"
	cd $(QCV_SOURCE) && cp "$$(cabal list-bin --builddir="$(QCV_BUILD)" exe:QCVEngine)" "$(QCVENGINE)"
	echo "$(QCV_HASH)" > "$(QCVENGINE).source"

# Refuse a generator binary that was not built from the vendored source.
check-qcvengine:
	@test "$$(cat "$(QCVENGINE).source" 2>/dev/null)" = "$(QCV_HASH)" || \
	  { echo "$(QCVENGINE) was not built from $(QCV_SOURCE); run 'make qcvengine'" >&2; exit 1; }

test-qcvengine:
	cd $(QCV_SOURCE) && cabal test --builddir="$(QCV_BUILD)" test:CodecCheck

FLAVOUR ?= cheriot
PORT ?= 6000
COV ?= 1
PLUSARGS ?=
IDLE_POLLS ?= $(if $(TRACE),80,600)
TRACE ?=
N ?= 20
GENERATOR ?=
ifeq ($(FLAVOUR),riscv)
ARCH := rv32emcZicsr_Zihpm_Zifencei
else ifeq ($(FLAVOUR),cheriot)
ARCH := rv32emcZicsr_Zihpm_Zifencei_Xcheriot
else
$(error FLAVOUR must be riscv or cheriot)
endif

# A control's grade reads every mismatch, so none may go unprinted (EXPECT reaches the
# simulator's make through run_pair.py).
CONTROL_ARGS = $(if $(EXPECT),+dii_sb_max_errors=1000000)

.PHONY: sail-libs build-xlm run-xlm vengine
SAIL_INPUTS ?= $(BUILD_DIR)/sail-inputs
export RISCV_SAIL_DIR ?= $(SAIL_INPUTS)/riscv-sail-model
export CHERIOT_SAIL_DIR ?= $(SAIL_INPUTS)/cheriot-sail-model
export SAIL_LIB_DIR ?= $(SAIL_INPUTS)/sail-0.19.1-runtime

sail-libs:
	$(MAKE) -C models/riscv_sail
	$(MAKE) -C models/cheriot_sail

build-xlm:
	./testrig_xlm_build.sh $(if $(filter 1,$(COV)),-c)

run-xlm:
	./testrig_xlm_run.sh -t $(FLAVOUR) $(if $(filter 1,$(COV)),-c) +dii_port=$(PORT) +dii_idle_polls=$(IDLE_POLLS) $(PLUSARGS) $(CONTROL_ARGS)

# Only the default binary carries a stamp; an explicit QCVENGINE is the caller's choice.
vengine: $(if $(filter $(BUILD_DIR)/bin/QCVEngine,$(QCVENGINE)),check-qcvengine)
	"$(QCVENGINE)" --single-implementation $(if $(filter rtl-meie,$(EXPECT)),--disable-shrink --no-save) --force-RVFI-v1 -A 127.0.0.1 -a $(PORT) \
	    -r $(ARCH) $(if $(TRACE),--trace-file "$(TRACE)",$(if $(GENERATOR),-I '^$(GENERATOR)$$',-x 'interrupt|unstructured') -n $(N)) \
	    --csr-exclude-regex '^reserved$$'

.PHONY: build-vlt run-vlt
build-vlt:
	./testrig_vlt_build.sh

run-vlt:
	./testrig_vlt_run.sh -t $(FLAVOUR) +dii_port=$(PORT) +dii_idle_polls=$(IDLE_POLLS) $(PLUSARGS) $(CONTROL_ARGS)

SIM ?= xlm
TIMEOUT ?= 600
.PHONY: replay
replay:
	python3 run_pair.py --sim "$(SIM)" --port "$(PORT)" --timeout "$(TIMEOUT)" $(if $(EXPECT),--expect "$(EXPECT)",$(if $(TRACE),,--cases "$(N)"))

.PHONY: testplan
testplan:
	python3 show_testplan.py

FLAVOURS := cheriot riscv
COMMON_FIELDS := rd pc trap mem insn intr mode
REGISTERED := $(addprefix testrig_,$(FLAVOURS)) \
  $(foreach f,$(FLAVOURS),$(addprefix testrig_$(f)_,interrupt unstructured irq_two_pending irqmut_swap irqmut_drop irqmask_external alias csrs intg xtrap)) \
  testrig_riscv_zcmp \
  $(foreach f,$(FLAVOURS),$(addprefix testrig_$(f)_corrupt_,$(COMMON_FIELDS))) \
  testrig_cheriot_corrupt_rdtag testrig_cheriot_corrupt_wtag

test_flavour = $(word 2,$(subst _, ,$@))
test_kind = $(word 3,$(subst _, ,$@))
test_field = $(word 4,$(subst _, ,$@))

.PHONY: $(REGISTERED)
$(REGISTERED): override TRACE :=
$(REGISTERED):
	$(MAKE) replay FLAVOUR=$(test_flavour) TRACE= $(case_$(test_kind))

case_ = N=100
case_interrupt = GENERATOR=interrupt N=100
case_unstructured = GENERATOR=unstructured N=100
# The controls' fixed stream: register writes, a store, a load and (CHERIoT) a capability store.
control_stream = reproducers/$(if $(filter cheriot,$(test_flavour)),dii_cap_,dii_)store_load.S
# The first retirement that exercises the field is corrupted on the RTL side.
case_corrupt = TRACE=$(control_stream) EXPECT=$(test_field) PLUSARGS="+dii_sb_corrupt=1 +dii_sb_corrupt_field=$(test_field)"
case_irqmut = GENERATOR=interrupt N=5 EXPECT=irq-$(test_field) PLUSARGS="+dii_irq_mutate=1 +dii_irq_mutate_kind=$(test_field)"
case_irq = TRACE=reproducers/dii_irq_two_pending.S
# A word stored at a PC, then fetched there; the CHERIoT stream derives its authority from MTDC.
case_alias = TRACE=reproducers/$(if $(filter cheriot,$(test_flavour)),dii_cap_,dii_)fetch_data_alias.S
# misa and mstatush; the CHERIoT expectation needs a core that reports no User mode there.
case_csrs = TRACE=reproducers/dii_rv32_machine_csrs_$(test_flavour).S
# Zcmp packets of several micro-ops (Zcmp is illegal in CHERIoT mode).
case_zcmp = TRACE=reproducers/zcmp_push_pop_ok.S
# One flipped integrity bit on the stream's load: the bus alert must fire, and nothing else.
case_intg = TRACE=$(control_stream) EXPECT=alert-bus PLUSARGS="+dii_intg_corrupt=1"
case_irqmask = SIM=xlm TRACE=reproducers/dii_irq_two_pending.S EXPECT=rtl-meie PLUSARGS="+dii_irq_mask_external"
# X on the trap bit of the second retirement: the RVFI monitor must report it, and nothing else.
case_xtrap = SIM=xlm TRACE=$(control_stream) EXPECT=x-trap PLUSARGS="+rvfi_x_trap=2"
