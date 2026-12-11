# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# Build the RVFI-DII model and bridge with a C/C++ compiler, GMP and zlib.
CHERIOT_SAIL_DIR ?= $(abspath $(CURDIR)/../../build/sail-inputs/cheriot-sail-model)
SAIL_RISCV_DIR   := $(CHERIOT_SAIL_DIR)/sail-riscv
GEN_C_DIR        := $(CHERIOT_SAIL_DIR)/generated_definitions/c

SAIL_LIB_DIR ?= $(abspath $(CURDIR)/../../build/sail-inputs/sail-0.19.1-runtime)

# ---------------------------------------------------------------------------
# Sources
# ---------------------------------------------------------------------------

# Generated Sail→C model (RVFI-DII variant)
MODEL_C := $(GEN_C_DIR)/riscv_rvfi_model_RV32.c

# Sail C runtime (plain .c files — no pre-built library needed)
SAIL_RUNTIME_SRCS := \
    $(SAIL_LIB_DIR)/sail.c \
    $(SAIL_LIB_DIR)/rts.c \
    $(SAIL_LIB_DIR)/elf.c \
    $(SAIL_LIB_DIR)/sail_failure.c

PLATFORM_SRCS := \
    $(SAIL_RISCV_DIR)/c_emulator/riscv_prelude.c \
    $(SAIL_RISCV_DIR)/c_emulator/riscv_platform_impl.c \
    $(SAIL_RISCV_DIR)/c_emulator/riscv_platform.c \
    $(SAIL_RISCV_DIR)/c_emulator/ibex_platform_csrs.c

# DPI wrapper (compiled as C++ with Sail headers already on the path)
DPI_SRCS := cheriot_sail_cosim_dpi.cc

ALL_SRCS := $(MODEL_C) $(PLATFORM_SRCS) $(SAIL_RUNTIME_SRCS) $(DPI_SRCS)

# ---------------------------------------------------------------------------
# Flags
# ---------------------------------------------------------------------------

CC     := gcc
CXX    := g++
CFLAGS := -O2 -fPIC \
    -DRVFI_DII \
    -DNO_BOOT_ROM=1 \
    -I$(SAIL_LIB_DIR) \
    -I$(SAIL_RISCV_DIR)/c_emulator \
    -I$(GEN_C_DIR) \
    $(shell pkg-config --cflags gmp) \
    $(shell pkg-config --cflags zlib)
CXXFLAGS := $(CFLAGS) -std=c++14

# -L paths for gmp/zlib are required in a nix devShell (they live under
# non-standard nix-store paths, not the linker's default search path).
LDFLAGS := -shared -Wl,-z,defs \
    $(shell pkg-config --libs gmp) \
    $(shell pkg-config --libs zlib) \
    -lpthread -ldl -lstdc++

OUT := libcheriotsail_rvfi.so

# ---------------------------------------------------------------------------
# Targets
# ---------------------------------------------------------------------------

.PHONY: all clean

all: $(OUT)

# If the generated .c is missing, regenerate it via the cheriot-sail Makefile.
# This requires sail on PATH (provided by the TestRIG nix develop shell).
$(MODEL_C):
	$(MAKE) -C $(CHERIOT_SAIL_DIR) generated_definitions/c/riscv_rvfi_model_RV32.c

BUILD_DIR := build

C_OBJS   := $(patsubst %.c,$(BUILD_DIR)/%.o,$(notdir $(filter %.c,$(ALL_SRCS))))
CXX_OBJS := $(patsubst %.cc,$(BUILD_DIR)/%.o,$(notdir $(filter %.cc,$(ALL_SRCS))))
ALL_OBJS := $(C_OBJS) $(CXX_OBJS)

$(BUILD_DIR):
	mkdir -p $@

define c_rule
$(BUILD_DIR)/$(notdir $(patsubst %.c,%.o,$(1))): $(1) | $(BUILD_DIR)
	$$(CC) $$(CFLAGS) -c $$< -o $$@
endef

define cxx_rule
$(BUILD_DIR)/$(notdir $(patsubst %.cc,%.o,$(1))): $(1) | $(BUILD_DIR)
	$$(CXX) $$(CXXFLAGS) -c $$< -o $$@
endef

$(foreach src,$(filter %.c,$(ALL_SRCS)),$(eval $(call c_rule,$(src))))
$(foreach src,$(filter %.cc,$(ALL_SRCS)),$(eval $(call cxx_rule,$(src))))

$(OUT): $(ALL_OBJS)
	$(CXX) $^ $(LDFLAGS) -o $@
	@echo "Built: $@"
	@nm $@ | grep -c "zrvfi_get_cheri_data" && \
	  echo "OK: zrvfi_get_cheri_data exported" || \
	  echo "WARN: zrvfi_get_cheri_data not found"
	@nm $@ | grep -c "cheriot_sail_cosim_step" && \
	  echo "OK: cheriot_sail_cosim_step exported" || \
	  echo "WARN: cheriot_sail_cosim_step not found"

clean:
	rm -rf $(OUT) $(BUILD_DIR)
