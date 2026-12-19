PYTHON ?= python3

.PHONY: check pdf hashes
check:
	$(PYTHON) -I verification/algebra524.py
	$(PYTHON) -I verification/grid524.py
	$(PYTHON) -I verification/seed7.py
	$(PYTHON) -I verification/numeric524.py --digits 120
	$(PYTHON) -I verification/interval524.py

pdf:
	mkdir -p build
	@set -eu; \
	for pass in 1 2 3; do \
		pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=build paper/main.tex > build/pass-$$pass.log; \
	done
	cp build/main.pdf paper/Sun524.pdf

hashes:
	sha256sum -c SHA256SUMS
