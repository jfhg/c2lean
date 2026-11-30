#!/usr/bin/env bash
# Out-of-tree smoke test: the user workflow, end to end, against the
# c2lean LIBRARY only -- a separate Lake project that requires c2lean,
# translates its own C file, builds, audits its proof and fuzzes its spec.
# Run from anywhere; part of tools/check.sh.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p Check
C2LEAN_STRICT=1 python3 ../../c2lean.py first.c -o First/Program.lean \
  --module First.Program --namespace First \
  --audit Check/Audit.lean --fuzz Check/Fuzz.lean --proofs First.Proof
lake build
lake env lean Check/Audit.lean               # fails on a missing/wrong proof
lake env lean --run Check/Fuzz.lean | tee Check/fuzz.log
grep -q "FUZZ-DONE findings=0" Check/fuzz.log
echo "outoftree: OK"
