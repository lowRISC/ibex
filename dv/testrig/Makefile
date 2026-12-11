# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

.DEFAULT_GOAL := help
BUILD_DIR := $(abspath build)
QCV_SOURCE := vendor/lowrisc_quickcheckvengine
QCV_BUILD := $(BUILD_DIR)/cabal
QCVENGINE ?= $(BUILD_DIR)/bin/QCVEngine

.PHONY: help qcvengine test-qcvengine
help:
	@echo "qcvengine        Build the pinned instruction generator"
	@echo "test-qcvengine   Run its codec tests"

qcvengine:
	cd $(QCV_SOURCE) && cabal build --builddir="$(QCV_BUILD)" exe:QCVEngine
	mkdir -p "$(dir $(QCVENGINE))"
	cd $(QCV_SOURCE) && cp "$$(cabal list-bin --builddir="$(QCV_BUILD)" exe:QCVEngine)" "$(QCVENGINE)"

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
	./testrig_xlm_run.sh -t $(FLAVOUR) $(if $(filter 1,$(COV)),-c) +dii_port=$(PORT) +dii_idle_polls=$(IDLE_POLLS) $(PLUSARGS)

vengine:
	"$(QCVENGINE)" --single-implementation --force-RVFI-v1 -A 127.0.0.1 -a $(PORT) \
	    -r $(ARCH) $(if $(TRACE),--trace-file "$(TRACE)",$(if $(GENERATOR),-I '^$(GENERATOR)$$',-x 'interrupt|unstructured') -n $(N)) \
	    --csr-exclude-regex '^reserved$$'

.PHONY: build-vlt run-vlt
build-vlt:
	./testrig_vlt_build.sh

run-vlt:
	./testrig_vlt_run.sh -t $(FLAVOUR) +dii_port=$(PORT) +dii_idle_polls=$(IDLE_POLLS) $(PLUSARGS)
