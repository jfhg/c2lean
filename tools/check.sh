#!/usr/bin/env bash
# Local acceptance gate — the checks CI would run, run locally:
#
#   1. make            regen + lake build (all GREEN proofs) + STRICT audit
#                      (proofs mid-migration show as AUDIT-PENDING)
#   2. frontend regression
#                      pointer IR translation regression tests
#   3. make calibrate  MCJIT ground truth: Lean machine == real machine code
#   4. leanchecker     kernel re-check from scratch of every built olean
#   5. fuzz            counterexample search against every Bool spec
#   6. ub_check        UB corpus verdicts vs examples/ub/manifest.tsv
#   7. san_check       machine (Safe32) vs clang ASan+UBSan / MSan on the
#                      same C and inputs (examples/san/manifest.tsv)
#   8. outoftree       a separate Lake project requiring c2lean translates,
#                      proves, audits and fuzzes its own C file
#                      (tests/outoftree/run.sh)
#
# Mid-migration proofs (Makefile PENDING_PROOFS; none at present) are
# imported by nothing, so lake/leanchecker/audit skip them; everything
# GREEN is fully kernel-checked twice (lake build + leanchecker --fresh).
#
# Everything here must pass before a phase is "done" (see the plan).
set -e
set -o pipefail
cd "$(dirname "$0")/.."
# Per-module build-time budget (seconds).  Tactic cost can grow
# geometrically with no error until a timeout (Phase 1: one `jump` step
# took 543 s), so a slow module FAILS the gate.  Only modules rebuilt in
# this run are timed (lake prints `Built <mod> (<t>)` for those) — which
# covers the regression case, since an edited proof is rebuilt.  Lake
# decides by content HASH, not mtime (`touch` rebuilds nothing), so to
# time every proof run with PROOF_TIME_ALL=1: it deletes the proof build
# artifacts first.
BUDGET=${PROOF_TIME_BUDGET:-180}
if [ "${PROOF_TIME_ALL:-0}" = 1 ]; then
  rm -rf .lake/build/lib/lean/Proofs .lake/build/lib/lean/Proofs.* \
         .lake/build/lib/lean/C2Lean/Proof
fi
LOG=$(mktemp)
trap 'rm -f "$LOG"' EXIT
echo "== make =="                && (cd examples && make) | tee "$LOG"
echo "== proof-time budget (${BUDGET}s) =="
python3 - "$LOG" "$BUDGET" <<'PY' || { echo "check: proof-time budget exceeded"; exit 1; }
import re, sys
log, budget = sys.argv[1], float(sys.argv[2])
bad = False
for ln in open(log, errors="replace"):
    m = re.search(r"Built ([A-Za-z0-9_.]+) \(([0-9.]+)(ms|s|m)\)", ln)
    if m:
        sec = float(m.group(2)) * {"ms": 0.001, "s": 1, "m": 60}[m.group(3)]
        if sec > budget:
            print(f"  OVER BUDGET: {m.group(1)} {sec:.1f}s")
            bad = True
sys.exit(1 if bad else 0)
PY
echo "== frontend regression ==" && python3 tests/frontend_regression.py
echo "== make calibrate =="      && (cd examples && make calibrate)
echo "== leanchecker =="         && lake env leanchecker --fresh Proofs
echo "== fuzz =="                && python3 tools/fuzz.py
echo "== ub corpus =="           && python3 tools/ub_check.py
echo "== sanitizer cross-check ==" && python3 tools/san_check.py
echo "== out-of-tree project ==" && bash tests/outoftree/run.sh
echo "check: ALL GREEN"
