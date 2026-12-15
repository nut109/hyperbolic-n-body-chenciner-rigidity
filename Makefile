CC      ?= gcc
CLANG   ?= clang-8
CXX     ?= g++

CFLAGS  := -std=c11 -O2 -fno-fast-math -ffp-contract=off -pthread -Wall -Wextra
CXXFLAGS:= -std=c++17 -O2 -fno-fast-math -ffp-contract=off -frounding-math -pthread -Wall -Wextra

# prove_euc_n7.c defines _POSIX_C_SOURCE unconditionally, which hides _SC_NPROCESSORS_ONLN on macOS.
# Supplying the feature macro here keeps the archived source file (and its SHA-256) unchanged.
ifeq ($(shell uname -s),Darwin)
code/prove_euc_n7_gcc code/prove_euc_n7_clang: CFLAGS += -D_DARWIN_C_SOURCE
endif

BINS := \
	code/prove_hyp_n456_gcc \
	code/prove_hyp_n456_clang \
	code/verify_hyp_boost \
	code/prove_euc_n7_gcc \
	code/prove_euc_n7_clang \
	code/verify_euc_n7_boost

.PHONY: all build check-fma sha256 verify-quick verify-all verify-all-logged check-conjecture61 pdf clean

all: build check-fma sha256

build: $(BINS)

code/prove_hyp_n456_gcc: code/prove_hyp_n456.c code/iv_core.h
	$(CC) $(CFLAGS) code/prove_hyp_n456.c -lm -o $@

code/prove_hyp_n456_clang: code/prove_hyp_n456.c code/iv_core.h
	$(CLANG) $(CFLAGS) code/prove_hyp_n456.c -lm -o $@

code/verify_hyp_boost: code/verify_hyp_boost.cpp
	$(CXX) $(CXXFLAGS) code/verify_hyp_boost.cpp -lmpfr -lgmp -lm -o $@

code/prove_euc_n7_gcc: code/prove_euc_n7.c
	$(CC) $(CFLAGS) code/prove_euc_n7.c -lm -o $@

code/prove_euc_n7_clang: code/prove_euc_n7.c
	$(CLANG) $(CFLAGS) code/prove_euc_n7.c -lm -o $@

code/verify_euc_n7_boost: code/verify_euc_n7_boost.cpp
	$(CXX) $(CXXFLAGS) code/verify_euc_n7_boost.cpp -lmpfr -lgmp -lm -o $@

check-fma: build
	@for bin in $(BINS); do \
		cnt=$$(objdump -d "$$bin" | grep -Ei 'v?fn?m(add|sub)' | wc -l | tr -d ' '); \
		echo "$$bin: $$cnt FMA instructions"; \
		test "$$cnt" -eq 0 || exit 1; \
	done

sha256:
	@if command -v sha256sum >/dev/null 2>&1; then \
		sha256sum -c SHA256SUMS; \
	else \
		shasum -a 256 -c SHA256SUMS; \
	fi

# Fast reproducibility check (<10 s on multi-core x86_64): H^2 n=4,5 + Prop 6.2 + S^2 MPFR cross-check
verify-quick: build
	./code/prove_hyp_n456_gcc 4
	./code/prove_hyp_n456_clang 4
	./code/verify_hyp_boost 4
	./code/prove_hyp_n456_gcc 5
	./code/prove_hyp_n456_clang 5
	./code/verify_hyp_boost 5

# Full 12-run cross-verification (H^2 n=4,5,6 and Euclidean n=7 across all three environments)
verify-all: verify-quick
	./code/prove_euc_n7_gcc
	./code/prove_euc_n7_clang
	./code/verify_euc_n7_boost
	./code/prove_hyp_n456_gcc 6
	./code/prove_hyp_n456_clang 6
	./code/verify_hyp_boost 6

# Full 12-run cross-verification with build/host/commit/hash provenance header
# Captures both stdout and stderr (including any FATAL diagnostics) and aborts on any non-zero exit code.
verify-all-logged: build check-fma
	@set -e; \
	mkdir -p logs_repro; \
	{ \
		echo "=== REPRODUCIBILITY PROVENANCE ==="; \
		date -u +"UTC timestamp : %Y-%m-%dT%H:%M:%SZ"; \
		echo "Host / Kernel : $$(uname -a)"; \
		echo "Git commit    : $$(git rev-parse HEAD 2>/dev/null || echo unknown)"; \
		echo "CC version    : $$($(CC) --version | head -n 1)"; \
		echo "CLANG version : $$($(CLANG) --version | head -n 1)"; \
		echo "CXX version   : $$($(CXX) --version | head -n 1)"; \
		echo "Source SHA256 :"; \
		(command -v sha256sum >/dev/null 2>&1 && sha256sum code/*.h code/*.c code/*.cpp || shasum -a 256 code/*.h code/*.c code/*.cpp); \
	} | tee logs_repro/provenance.txt; \
	for cmd in \
		"./code/prove_hyp_n456_gcc 4:hyp_n4_gcc.log" \
		"./code/prove_hyp_n456_clang 4:hyp_n4_clang.log" \
		"./code/verify_hyp_boost 4:hyp_n4_boost_mpfr.log" \
		"./code/prove_hyp_n456_gcc 5:hyp_n5_gcc.log" \
		"./code/prove_hyp_n456_clang 5:hyp_n5_clang.log" \
		"./code/verify_hyp_boost 5:hyp_n5_boost_mpfr.log" \
		"./code/prove_hyp_n456_gcc 6:hyp_n6_gcc.log" \
		"./code/prove_hyp_n456_clang 6:hyp_n6_clang.log" \
		"./code/verify_hyp_boost 6:hyp_n6_boost_mpfr.log" \
		"./code/prove_euc_n7_gcc:euc_n7_gcc.log" \
		"./code/prove_euc_n7_clang:euc_n7_clang.log" \
		"./code/verify_euc_n7_boost:euc_n7_boost_mpfr.log"; do \
		c="$${cmd%%:*}"; f="$${cmd##*:}"; \
		echo "Running $$c -> logs_repro/$$f"; \
		{ cat logs_repro/provenance.txt; echo "Command       : $$c"; echo "======================================================================"; } > "logs_repro/$$f"; \
		$$c >> "logs_repro/$$f" 2>&1 || { echo "FAILED: $$c (see logs_repro/$$f)" >&2; exit 1; }; \
	done

# Reproduce Section 6 full-simplex numerical check for Conjecture 6.1 (10,000 binary64 + 478 60-digit checks)
check-conjecture61:
	python3 scripts/check_conjecture61.py

pdf:
	cd paper && pdflatex -interaction=nonstopmode main.tex && pdflatex -interaction=nonstopmode main.tex && pdflatex -interaction=nonstopmode main.tex

clean:
	rm -f $(BINS) code/*.o paper/*.aux paper/*.log paper/*.out paper/*.toc paper/*.fls paper/*.fdb_latexmk
