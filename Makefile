CC := clang
ARCH_FLAGS := -arch arm64 -mcpu=native
BUILD := build

.PHONY: all smoke extract lean clean

all: smoke extract

$(BUILD):
	mkdir -p $(BUILD)

$(BUILD)/smoke.o: asm/smoke.S | $(BUILD)
	$(CC) $(ARCH_FLAGS) -c $< -o $@

$(BUILD)/smoke_bench: $(BUILD)/smoke.o bench/smoke_bench.c
	$(CC) $(ARCH_FLAGS) -O3 bench/smoke_bench.c $(BUILD)/smoke.o -o $@

smoke: $(BUILD)/smoke_bench
	./$(BUILD)/smoke_bench

extract: $(BUILD)/smoke.o
	python3 scripts/extract_macho_text.py $(BUILD)/smoke.o \
		--out SimdJson/Generated/SmokeCode.lean \
		--namespace SimdJson.Generated \
		--def-name prefixXorWords

lean: extract
	lake build SimdJson

clean:
	rm -rf $(BUILD)

SIMDJSON_PREFIX := $(shell brew --prefix simdjson 2>/dev/null || echo /opt/homebrew/opt/simdjson)

$(BUILD)/simdjson_baseline: bench/simdjson_baseline.cpp | $(BUILD)
	clang++ $(ARCH_FLAGS) -O3 -std=c++17 -I$(SIMDJSON_PREFIX)/include $< $(SIMDJSON_PREFIX)/lib/libsimdjson_static.a -o $@

baseline: $(BUILD)/simdjson_baseline
	./$(BUILD)/simdjson_baseline
