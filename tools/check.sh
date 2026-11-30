#!/usr/bin/env bash
# Local acceptance gate — the checks CI would run, run locally:
#
#   1. make            regen + lake build + STRICT axiom audit
#   2. make calibrate  MCJIT ground truth: Lean machine == real machine code
#   3. leanchecker     kernel re-check of every built olean (--fresh)
#   4. fuzz            counterexample search against every Bool spec
#   5. ub_check        UB corpus verdicts vs examples/ub/manifest.tsv
#
# Everything here must pass before a phase is "done" (see the plan).
# leanchecker re-checks from scratch: ~1-2 min; the rest are seconds.
set -e
cd "$(dirname "$0")/.."
echo "== make =="                && (cd examples && make)
echo "== make calibrate =="      && (cd examples && make calibrate)
echo "== leanchecker =="         && lake env leanchecker --fresh Proofs
echo "== fuzz =="                && python3 tools/fuzz.py
echo "== ub corpus =="           && python3 tools/ub_check.py
echo "check: ALL GREEN"
