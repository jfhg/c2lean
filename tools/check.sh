#!/usr/bin/env bash
# Local acceptance gate — the checks CI would run, run locally:
#
#   1. make            regen + lake build (all GREEN proofs) + STRICT audit
#                      (proofs mid-migration show as AUDIT-PENDING)
#   2. make calibrate  MCJIT ground truth: Lean machine == real machine code
#   3. leanchecker     kernel re-check from scratch of every built olean
#   4. fuzz            counterexample search against every Bool spec
#   5. ub_check        UB corpus verdicts vs examples/ub/manifest.tsv
#
# Mid-migration proofs (Addtwice/Sum/Xtea/Qsort/DijMin — see TODO.md) are
# imported by nothing, so lake/leanchecker/audit skip them; everything
# GREEN is fully kernel-checked twice (lake build + leanchecker --fresh).
#
# Everything here must pass before a phase is "done" (see the plan).
set -e
cd "$(dirname "$0")/.."
echo "== make =="                && (cd examples && make)
echo "== make calibrate =="      && (cd examples && make calibrate)
echo "== leanchecker =="         && lake env leanchecker --fresh Proofs
echo "== fuzz =="                && python3 tools/fuzz.py
echo "== ub corpus =="           && python3 tools/ub_check.py
echo "check: ALL GREEN"
