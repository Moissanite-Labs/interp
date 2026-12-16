SHELL := /bin/bash
PYTHON ?= python3

.PHONY: all lean test-hygiene test-theory verify-theory verify-gl-gauge verify-polymer-lean verify-whitening-hadamard verify-arms paper-assets check-paper-assets test-paper-assets clean

all: test-hygiene verify-theory verify-gl-gauge verify-polymer-lean verify-whitening-hadamard verify-arms verify-fisher check-paper-assets test-paper-assets

.PHONY: verify-fisher sanitize-fisher

verify-fisher:
	@CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=2 HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 $(PYTHON) -I -B tests/run_checks.py --verify-fisher

sanitize-fisher:
	@set -eu; tmp=$$(mktemp -d); trap 'rm -f -- "$$tmp/sanitize"; rmdir -- "$$tmp"' EXIT; \
	$(CC) -std=c11 -O3 -Wall -Wextra -Werror -pedantic -fsanitize=address,undefined \
		-fno-sanitize-recover=all -fno-omit-frame-pointer -no-pie \
		fisher-geodesic/csrc/*.c -lm -o "$$tmp/sanitize"; "$$tmp/sanitize"

lean:
	@CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 $(PYTHON) -I -B tests/run_checks.py --lean

test-hygiene:
	@CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 $(PYTHON) -I -B tests/run_checks.py --test-hygiene

test-theory:
	@CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 $(PYTHON) -I -B tests/run_checks.py --test-theory

verify-theory:
	@CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 $(PYTHON) -I -B tests/run_checks.py --verify-theory

verify-gl-gauge:
	@CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 $(PYTHON) -I -B tests/run_checks.py --verify-gl-gauge

verify-polymer-lean:
	@CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 $(PYTHON) -I -B tests/run_checks.py --verify-polymer-lean

verify-whitening-hadamard:
	@CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 $(PYTHON) -I -B tests/run_checks.py --verify-whitening-hadamard

verify-arms:
	@CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 $(PYTHON) -I -B tests/run_checks.py --verify-arms

paper-assets:
	@CUDA_VISIBLE_DEVICES="" SOURCE_DATE_EPOCH=0 TZ=UTC PYTHONDONTWRITEBYTECODE=1 $(PYTHON) -I -B scripts/generate_paper_assets.py

check-paper-assets:
	@CUDA_VISIBLE_DEVICES="" SOURCE_DATE_EPOCH=0 TZ=UTC PYTHONDONTWRITEBYTECODE=1 $(PYTHON) -I -B tests/run_checks.py --check-paper-assets

test-paper-assets:
	@CUDA_VISIBLE_DEVICES="" SOURCE_DATE_EPOCH=0 TZ=UTC PYTHONDONTWRITEBYTECODE=1 $(PYTHON) -I -B tests/run_checks.py --test-paper-assets

clean:
	rm -rf theory-lean/lean/.lake gl-gauge-theory/lean/.lake polymer-lean/lean/.lake whitening-hadamard-lean/lean/.lake __pycache__ tests/__pycache__ scripts/__pycache__ \
		theory-lean/__pycache__ gl-gauge-theory/__pycache__ polymer-lean/__pycache__ whitening-hadamard-lean/__pycache__ superposition-grokking/__pycache__ \
		real-llm-tomography/__pycache__ platos-key-base-instruct/__pycache__ cross-family-stitching/__pycache__ \
		whitened-platos-key/__pycache__ simplex-polymer/__pycache__
