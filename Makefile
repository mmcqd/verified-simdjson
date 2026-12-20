CC := clang
CXX := clang++
UNAME_S := $(shell uname -s)
ifeq ($(UNAME_S),Darwin)
  ARCH_FLAGS := -arch arm64 -mcpu=native
  EXE_AS_FLAGS := -arch arm64
else
  ARCH_FLAGS := -march=armv8.4-a+aes+sha3
  EXE_AS_FLAGS := -march=armv8.4-a+aes+sha3
endif
BUILD := build
SIMDJSON_PREFIX := $(shell brew --prefix simdjson 2>/dev/null || echo /opt/homebrew/opt/simdjson)

.PHONY: all smoke stage1-block stage1 extract renumber lean baseline clean exe gen-exe exe-check exe-bench inproc-bench bench-deps bench-image

all: smoke stage1-block stage1 extract

$(BUILD):
	mkdir -p $(BUILD)

$(BUILD)/smoke.o: asm/smoke.S | $(BUILD)
	$(CC) $(ARCH_FLAGS) -c $< -o $@

$(BUILD)/smoke_bench: $(BUILD)/smoke.o bench/smoke_bench.c
	$(CC) $(ARCH_FLAGS) -O3 bench/smoke_bench.c $(BUILD)/smoke.o -o $@

smoke: $(BUILD)/smoke_bench
	./$(BUILD)/smoke_bench

$(BUILD)/stage1_block.o: asm/stage1_block.S | $(BUILD)
	$(CC) $(ARCH_FLAGS) -c $< -o $@

$(BUILD)/stage1_block_test: $(BUILD)/stage1_block.o bench/stage1_block_test.c
	$(CC) $(ARCH_FLAGS) -O3 bench/stage1_block_test.c $(BUILD)/stage1_block.o -o $@

stage1-block: $(BUILD)/stage1_block_test
	./$(BUILD)/stage1_block_test

$(BUILD)/stage1.o: asm/stage1.S | $(BUILD)
	$(CC) $(ARCH_FLAGS) -c $< -o $@

$(BUILD)/stage1_lut.o: asm/stage1_lut.c include/verified_simdjson.h | $(BUILD)
	$(CC) $(ARCH_FLAGS) -O3 -Iinclude -c $< -o $@

$(BUILD)/stage1_bench: $(BUILD)/stage1.o $(BUILD)/stage1_lut.o bench/stage1_bench.cpp include/verified_simdjson.h
	$(CXX) $(ARCH_FLAGS) -O3 -std=c++20 -Iinclude -I$(SIMDJSON_PREFIX)/include \
		bench/stage1_bench.cpp $(BUILD)/stage1.o $(BUILD)/stage1_lut.o \
		$(SIMDJSON_PREFIX)/lib/libsimdjson_static.a -o $@

stage1: $(BUILD)/stage1_bench
	./$(BUILD)/stage1_bench

$(BUILD)/stage2.o: asm/stage2.S | $(BUILD)
	$(CC) $(ARCH_FLAGS) -c $< -o $@

extract: $(BUILD)/smoke.o $(BUILD)/stage1_block.o $(BUILD)/stage1.o $(BUILD)/stage2.o
	python3 scripts/extract_macho_text.py $(BUILD)/smoke.o \
		--out SimdJson/Generated/SmokeCode.lean \
		--namespace SimdJson.Generated \
		--def-name prefixXorWords
	python3 scripts/extract_macho_text.py $(BUILD)/stage1_block.o \
		--out SimdJson/Generated/Stage1BlockCode.lean \
		--namespace SimdJson.Generated \
		--def-name stage1BlockWords
	python3 scripts/extract_macho_text.py $(BUILD)/stage1.o \
		--out SimdJson/Generated/Stage1Code.lean \
		--namespace SimdJson.Generated \
		--def-name stage1Words
	@if [ -f SimdJson/Generated/Stage1Labels.lean ]; then \
		cp SimdJson/Generated/Stage1Labels.lean $(BUILD)/Stage1Labels.prev.lean; fi
	python3 scripts/gen_labels.py $(BUILD)/stage1.o \
		--out SimdJson/Generated/Stage1Labels.lean \
		--namespace SimdJson.Generated.Stage1Labels
	python3 scripts/extract_macho_text.py $(BUILD)/stage2.o \
		--out SimdJson/Generated/Stage2Code.lean \
		--namespace SimdJson.Generated \
		--def-name stage2Words
	@if [ -f SimdJson/Generated/Stage2Labels.lean ]; then \
		cp SimdJson/Generated/Stage2Labels.lean $(BUILD)/Stage2Labels.prev.lean; fi
	python3 scripts/gen_labels.py $(BUILD)/stage2.o \
		--out SimdJson/Generated/Stage2Labels.lean \
		--namespace SimdJson.Generated.Stage2Labels

# After `make extract` changed the code layout: shift the literal offsets inside the block
# proofs (dry run; use `make renumber APPLY=--apply` to rewrite the files).
renumber:
	python3 scripts/renumber_offsets.py --old $(BUILD)/Stage1Labels.prev.lean \
		--new SimdJson/Generated/Stage1Labels.lean $(APPLY) SimdJson/Proofs/*.lean

lean: extract
	lake build SimdJson

$(BUILD)/simdjson_baseline: bench/simdjson_baseline.cpp | $(BUILD)
	$(CXX) $(ARCH_FLAGS) -O3 -std=c++17 -I$(SIMDJSON_PREFIX)/include $< \
		$(SIMDJSON_PREFIX)/lib/libsimdjson_static.a -o $@

baseline: $(BUILD)/simdjson_baseline
	./$(BUILD)/simdjson_baseline

clean:
	rm -rf $(BUILD)

# ---- the whole parser as one Linux executable -------------------------------------------------
# asm/simdjson.S is generated (and committed): both kernels, their tables and the program around
# them in one assembly file. `make exe` assembles it and wraps the bytes in a static ELF,
# exe/simdjson, which is committed too: it is the file the end-to-end theorem is about
# (SimdJson/Exe/Statement.lean pins its SHA-256).
$(BUILD)/tapespec/tables.bin: scripts/spec/tables_dump.cpp bench/exp2/s2_tables.h | $(BUILD)
	mkdir -p $(BUILD)/tapespec
	$(CXX) -std=c++20 -O2 -Ibench/exp2 scripts/spec/tables_dump.cpp -o $(BUILD)/tapespec/tables_dump
	./$(BUILD)/tapespec/tables_dump $@

gen-exe: $(BUILD)/tapespec/tables.bin
	python3 scripts/gen_exe.py

exe/simdjson: asm/simdjson.S scripts/mkelf.py scripts/gen_exe.py | $(BUILD)
	mkdir -p $(BUILD)/exe exe
	$(CC) $(EXE_AS_FLAGS) -c asm/simdjson.S -o $(BUILD)/exe/simdjson.o
	python3 scripts/mkelf.py $(BUILD)/exe/simdjson.o $@

exe: exe/simdjson

bench-deps:
	bash scripts/fetch_bench_deps.sh

bench-image: bench/exe/Dockerfile
	docker build -t verified-simdjson-bench:trixie -f bench/exe/Dockerfile .

# Needs Docker with the image debian:bookworm, and the tape lists written by
# scripts/spec/check_json_spec.py (`tape stage2 ...`).
exe-check: exe/simdjson
	python3 -I scripts/exe_check.py $(wildcard build/spec_check_*/tapelist.txt)

# Whole-process speed of exe/simdjson against programs built from simdjson, yyjson and sonic-cpp
# (bench/exe/), in a Linux container. Run `make bench-deps bench-image` first on a fresh clone.
exe-bench: exe/simdjson
	python3 -I scripts/exe_bench.py

# The kernels called in process against the same libraries, the same harness on macOS and in
# the Linux container (bench/exe/inproc_bench.cpp): input in memory, warm buffers, parse only.
inproc-bench:
	python3 -I scripts/inproc_bench.py
