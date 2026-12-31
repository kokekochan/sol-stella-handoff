SHELL := /bin/sh
PYTHON ?= python3
OUT ?= .build/rerun
JOBS ?= 3

.PHONY: bootstrap demo probe test check beta alpha verify reproduce page assembly lineage page-test

bootstrap:
	@tools/build.sh

demo: bootstrap
	@$(PYTHON) -m soleil trace --policy 0xa5

probe: bootstrap
	@$(PYTHON) -m soleil probe

test: bootstrap
	@$(PYTHON) -m unittest discover -s tests -v

check: bootstrap
	@$(PYTHON) -m soleil check --policy 0xa5

beta:
	@tools/beta.sh

alpha:
	@tools/alpha.sh

# Lean checks the recorded costs and state table. No network service is called.
verify: beta
	@cd .build/BetaEvolve && lake env lean ../../experiments/beta/Clip.lean
	@$(PYTHON) -c 'from experiments.validate import check_lean, ROOT; check_lean(ROOT / "results")'

# Run the three arms and check the new results. Preserve tracked evidence.
reproduce: bootstrap beta alpha
	@$(PYTHON) -m experiments.catalog --out "$(OUT)" --jobs "$(JOBS)"
	@$(PYTHON) -m experiments.beta.run --out "$(OUT)"
	@$(PYTHON) -m experiments.beta.restart --out "$(OUT)"
	@.build/google/bin/python -m experiments.alpha.run --out "$(OUT)"
	@$(PYTHON) -m experiments.validate --out "$(OUT)"
	@$(PYTHON) -m experiments.assembly --out "$(OUT)"
	@$(PYTHON) -m experiments.lineage --out "$(OUT)" --dest "$(OUT)" --sweep --jobs "$(JOBS)"
	@$(PYTHON) -m experiments.compare "$(OUT)"

page: bootstrap
	@$(PYTHON) -m demo.page --out results

assembly: bootstrap
	@$(PYTHON) -m experiments.assembly --out results


lineage: bootstrap
	@$(PYTHON) -m experiments.lineage
	@cmp results/lineage.json .build/lineage/lineage.json

page-test:
	@$(PYTHON) tools/test_page.py
