PYTHON ?= python3
PDFLATEX ?= pdflatex

.PHONY: check demo proofs examples paper arxiv

check: proofs examples demo

build:
	mkdir -p build

proofs: | build
	@$(PYTHON) lean/verify.py > build/verification.txt || { cat build/verification.txt; exit 1; }
	@tail -n 1 build/verification.txt

examples: | build
	@$(PYTHON) examples/examples.py > build/examples.txt || { cat build/examples.txt; exit 1; }
	@tail -n 3 build/examples.txt

demo: | build
	@lake build > build/lake.log 2>&1 || { cat build/lake.log; exit 1; }
	@lake env lean --run lean/FiveCells.lean

paper: | build
	@set -e; cd paper; for pass in 1 2 3; do \
		$(PDFLATEX) -no-shell-escape -interaction=nonstopmode -file-line-error \
		  -halt-on-error -output-directory=../build main.tex > ../build/pass-$$pass.txt || \
		  { tail -n 40 ../build/pass-$$pass.txt; exit 1; }; \
	done
	@if grep -E 'undefined references|undefined citations|Rerun to get cross-references right' build/main.log; then exit 1; fi
	@echo "Wrote build/main.pdf"

arxiv: proofs examples
	$(PYTHON) scripts/package_arxiv.py
