CC      ?= gcc
CLANG   ?= clang-8
CXX     ?= g++

CFLAGS  := -std=c11 -O2 -fno-fast-math -ffp-contract=off -pthread -Wall -Wextra
CXXFLAGS:= -std=c++17 -O2 -fno-fast-math -ffp-contract=off -frounding-math -pthread -Wall -Wextra

BINS := \
	code/prove_hyp_n456_gcc \
	code/prove_hyp_n456_clang \
	code/verify_hyp_boost \
	code/prove_euc_n7_gcc \
	code/prove_euc_n7_clang \
	code/verify_euc_n7_boost

.PHONY: all build check-fma sha256 verify-quick verify-all pdf clean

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
		cnt=$$(objdump -d "$$bin" | grep -E 'v?fm(add|sub|nmadd|nmsub)' | wc -l | tr -d ' '); \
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

pdf:
	cd paper && pdflatex -interaction=nonstopmode main.tex && pdflatex -interaction=nonstopmode main.tex && pdflatex -interaction=nonstopmode main.tex

clean:
	rm -f $(BINS) code/*.o paper/*.aux paper/*.log paper/*.out paper/*.toc paper/*.fls paper/*.fdb_latexmk
