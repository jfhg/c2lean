# UB corpus — negative tests (Phase 0 acceptance)

Tiny C snippets, each containing exactly one known instance of C
undefined behavior, and each *correct* as a Lean translation: the point
is that the machine must NOT silently swallow the bug.  `manifest.tsv`
lists, per entry: file, function, parameter count, fuel, and the verdict
expected from the current semantics.

Rows run under Flat32 (default) or Safe32 (6th column, with the caller's
regions and an optional sample precondition in columns 7–8).  Flat32
detects the integer UB (Phase 1: sovfl, shift32, divzero); Safe32 adds
memory UB (Phase 2: offbyone, uninit).  Deliberately NOT detected, each
with a row documenting it: an overflow into an adjacent ALLOCATED object
(no provenance; guard gaps planned), and retlocal (only UB once
dereferenced, and the frontend cannot yet translate such a caller).

    python3 tools/ub_check.py        # from the repo root

Verdicts: `detected` (machine returned `Res.err` on some sample),
`not-detected`, `refused` (the frontend rejected the IR — counted as
not-detected; e.g. `sdiv` is not translated until Phase 1).
