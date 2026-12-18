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
