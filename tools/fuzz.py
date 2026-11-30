#!/usr/bin/env python3
"""Counterexample search (Phase 0.5): run the Lean machine on random
inputs and evaluate the executable twin of every Bool spec.

The machine, the spec twins (`<fn>_ccheck`) and the sampling runners are
all GENERATED (`make gen` writes one runner per example program,
examples/build/Check/<Prog>Fuzz.lean); this wrapper only sets the
tunables, runs every runner and interprets the verdicts.  A `violated` verdict is a counterexample to a spec someone
believes; a `ub` verdict is the machine reporting undefined behavior
(Phase 1+ semantics).  Neither should ever appear for a proven corpus.

    python3 tools/fuzz.py [--seed N] [--samples N] [--fuel N]

Exit codes: 0 no findings, 1 findings (counterexamples/UB), 2 tool error.
Run `make` (or `make gen`) in examples/ first to (re)generate the corpus.
"""
import argparse, glob, os, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
RUNNERS = os.path.join("examples", "build", "Check", "*Fuzz.lean")

def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--seed", default="12345")
    ap.add_argument("--samples", default="200", help="samples per spec")
    ap.add_argument("--fuel", default="4000", help="machine steps per sample")
    a = ap.parse_args()
    runners = sorted(os.path.relpath(p, ROOT) for p in glob.glob(os.path.join(ROOT, RUNNERS)))
    if not runners:
        sys.exit(f"fuzz: no {RUNNERS} — run `make gen` in examples/ first")
    # The runner imports the BUILT program module: rebuild it first, or a
    # `make gen` after a spec edit would fuzz the previous (stale) spec.
    b = subprocess.run(["lake", "build", "Generated"], cwd=ROOT,
                       capture_output=True, text=True)
    if b.returncode != 0:
        print(b.stdout + b.stderr, file=sys.stderr)
        sys.exit("fuzz: building the generated program failed")
    env = dict(os.environ, FUZZ_SEED=a.seed, FUZZ_SAMPLES=a.samples,
               FUZZ_FUEL=a.fuel)
    findings = 0
    for runner in runners:
        r = subprocess.run(["lake", "env", "lean", "--run", runner],
                           cwd=ROOT, env=env, capture_output=True, text=True)
        lines = r.stdout.splitlines()
        for ln in lines:
            if ln.startswith(("FUZZ-FIND", "FUZZ-STATS")):
                print(ln)
        done = [ln for ln in lines if ln.startswith("FUZZ-DONE")]
        if r.returncode != 0 or not done:
            print(f"fuzz: runner {runner} failed", file=sys.stderr)
            print(r.stderr, file=sys.stderr)
            sys.exit(2)
        findings += int(done[0].split("findings=")[1])
    print(f"FUZZ-DONE findings={findings}")
    if findings:
        print(f"fuzz: {findings} FINDING(S) — see FUZZ-FIND lines above")
        sys.exit(1)
    print("fuzz: clean")

if __name__ == "__main__":
    main()
