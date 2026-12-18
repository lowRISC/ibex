# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# Build the RVFI-DII model and bridge with a C/C++ compiler, GMP and zlib.
RISCV_SAIL_DIR ?= $(abspath $(CURDIR)/../../build/sail-inputs/riscv-sail-model)
SAIL_LIB_DIR   ?= $(abspath $(CURDIR)/../../build/sail-inputs/sail-0.19.1-runtime)
GEN_C_DIR      := $(RISCV_SAIL_DIR)/generated_definitions/c
EMU_DIR        := $(RISCV_SAIL_DIR)/c_emulator
SOFTFLOAT_DIR  := $(EMU_DIR)/SoftFloat-3e
SOFTFLOAT_BLD  := $(SOFTFLOAT_DIR)/build/Linux-RISCV-GCC
SOFTFLOAT_LIB  := $(SOFTFLOAT_BLD)/softfloat.a

MODEL_C := $(GEN_C_DIR)/riscv_rvfi_model_RV32.c
SAIL_RUNTIME_SRCS := $(addprefix $(SAIL_LIB_DIR)/,sail.c rts.c elf.c sail_failure.c)
PLATFORM_SRCS := $(addprefix $(EMU_DIR)/,riscv_prelude.c riscv_platform_impl.c riscv_platform.c \
                   riscv_softfloat.c ibex_platform_csrs.c)
DPI_SRCS := riscv_sail_cosim_dpi.cc

ALL_SRCS := $(MODEL_C) $(PLATFORM_SRCS) $(SAIL_RUNTIME_SRCS) $(DPI_SRCS)

CC     := gcc
CXX    := g++
CFLAGS := -O2 -fPIC -fvisibility=hidden \
    -DRVFI_DII \
    -I$(SAIL_LIB_DIR) \
    -I$(EMU_DIR) \
    -I$(GEN_C_DIR) \
    -I$(SOFTFLOAT_DIR)/source/include \
    $(shell pkg-config --cflags gmp) \
    $(shell pkg-config --cflags zlib)
CXXFLAGS := $(CFLAGS) -std=c++14

LDFLAGS := -shared -Wl,-z,defs -Wl,-Bsymbolic \
    $(shell pkg-config --libs gmp) \
    $(shell pkg-config --libs zlib) \
    -lpthread -ldl -lstdc++

OUT := libriscvsail_rvfi.so

.PHONY: all clean check-model-c model-c-stamp

all: $(OUT)

MODEL_SAIL_STAMP := $(CURDIR)/model_sail.sha256
MODEL_SAIL_HASHES = cd $(RISCV_SAIL_DIR) && find model -name '*.sail' | \
    LC_ALL=C sort | xargs sha256sum

check-model-c:
	@cur="$$( $(MODEL_SAIL_HASHES) )"; \
	if [ "$$cur" != "$$(sed '/^#/d; /^$$/d' $(MODEL_SAIL_STAMP) 2>/dev/null)" ]; then \
	  echo "ERROR: model .sail sources differ from $(MODEL_SAIL_STAMP), the state $(MODEL_C)" >&2; \
	  echo "  was last brought up to date with; apply the change to it," \
	    "then 'make model-c-stamp':" >&2; \
	  echo "$$cur" | diff $(MODEL_SAIL_STAMP) - | sed -n 's/^[<>] [0-9a-f]*  /  /p' | sort -u >&2; \
	  exit 1; \
	fi

model-c-stamp:
	{ sed -n '1,4p' $(firstword $(MAKEFILE_LIST)); \
	  ( $(MODEL_SAIL_HASHES) ); } > $(MODEL_SAIL_STAMP)

$(MODEL_C):
	$(MAKE) -C $(RISCV_SAIL_DIR) generated_definitions/c/riscv_rvfi_model_RV32.c

$(SOFTFLOAT_LIB):
	$(MAKE) -C $(SOFTFLOAT_BLD) SOFTFLOAT_OPTS="-DSOFTFLOAT_ROUND_ODD -fPIC -fvisibility=hidden"

BUILD_DIR := build

C_OBJS   := $(patsubst %.c,$(BUILD_DIR)/%.o,$(notdir $(filter %.c,$(ALL_SRCS))))
CXX_OBJS := $(patsubst %.cc,$(BUILD_DIR)/%.o,$(notdir $(filter %.cc,$(ALL_SRCS))))

$(BUILD_DIR):
	mkdir -p $@

define c_rule
$(BUILD_DIR)/$(notdir $(patsubst %.c,%.o,$(1))): $(1) | $(BUILD_DIR)
	$$(CC) $$(CFLAGS) -c $$< -o $$@
endef

define cxx_rule
$(BUILD_DIR)/$(notdir $(patsubst %.cc,%.o,$(1))): $(1) riscv_sail_cosim_dpi.h | $(BUILD_DIR)
	$$(CXX) $$(CXXFLAGS) -c $$< -o $$@
endef

$(foreach src,$(filter %.c,$(ALL_SRCS)),$(eval $(call c_rule,$(src))))
$(foreach src,$(filter %.cc,$(ALL_SRCS)),$(eval $(call cxx_rule,$(src))))

$(OUT): $(C_OBJS) $(CXX_OBJS) $(SOFTFLOAT_LIB) | check-model-c
	$(CXX) $(C_OBJS) $(CXX_OBJS) $(SOFTFLOAT_LIB) $(LDFLAGS) -o $@
	@echo "Built: $@"
	@test "$$(nm -D --defined-only $@ | grep -c ' T z')" = 0 || \
	  { echo "ERROR: $@ exports Sail model symbols; they would" \
	      "clash with the CHERIoT model" >&2; exit 1; }
	@nm -D --defined-only $@ | grep -q ' T riscv_sail_cosim_step$$' || \
	  { echo "ERROR: $@ does not export riscv_sail_cosim_step" >&2; exit 1; }

clean:
	rm -rf $(OUT) $(BUILD_DIR)
	-$(MAKE) -C $(SOFTFLOAT_BLD) clean
