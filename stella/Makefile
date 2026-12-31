SHELL := /bin/sh
PYTHON ?= python3
SOLEIL_REPO ?= ../soleil
export SOLEIL_REPO
export LC_ALL := C

.PHONY: demo inputs bootstrap test lean page-test reproduce check

demo: reproduce

inputs:
	@$(PYTHON) duet/inputs.py

bootstrap: inputs
	@$(MAKE) -C "$(SOLEIL_REPO)" bootstrap

test:
	@$(PYTHON) duet/test_model.py

lean:
	@$(PYTHON) duet/check_lean.py

page-test:
	@$(PYTHON) duet/test_page.py

# All repeat measurements stay under .build. No edits to the recorded evidence.
reproduce: bootstrap
	@$(PYTHON) duet/run.py
	@$(PYTHON) duet/proof.py .build/repeat
	@$(PYTHON) duet/page.py .build/repeat
	@for f in observations.json native.log Handoff.lean sol-stella.html; do \
		cmp "duet/results/$$f" ".build/repeat/$$f" || exit 1; echo "Exact match $$f"; \
	done

check: test reproduce lean
