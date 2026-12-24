.PHONY: all run test scro chart charts dashboard hashes preflight lean clean

PY ?= python3

all: run scro test hashes

run:
	$(PY) scripts/run_all.py

scro:
	$(PY) 02_scro/validators/validate_scro.py --out 02_scro/reports/scro_audit.json

chart charts:
	$(PY) scripts/make_charts.py --out reports/charts

dashboard:
	$(PY) scripts/make_charts.py --out reports/charts
	$(PY) scripts/make_dashboard.py --out reports/charts

test:
	$(PY) 01_naive_computational/tests/test_gns_finite_model.py

hashes:
	$(PY) scripts/make_manifest.py
	$(PY) scripts/verify_hashes.py

preflight:
	./scripts/preflight.sh

lean:
	./scripts/verify_lean.sh
	./04_palomar/scripts/check.sh

clean:
	find . -name __pycache__ -type d -prune -exec rm -rf {} +
