# UB corpus — negative tests (Phase 0 acceptance)

Tiny C snippets, each containing exactly one known instance of C
undefined behavior, and each *correct* as a Lean translation: the point
is that the machine must NOT silently swallow the bug.  `manifest.tsv`
lists, per entry: file, function, parameter count, fuel, and the verdict
expected from the current semantics.

Today (wrapping, total-memory semantics) no entry is detectable, so the
expected verdict is `not-detected` everywhere — that is the acceptance
baseline Phases 1–2 flip, entry by entry, to `detected`.

    python3 tools/ub_check.py        # from the repo root

Verdicts: `detected` (machine returned `Res.err` on some sample),
`not-detected`, `refused` (the frontend rejected the IR — counted as
not-detected; e.g. `sdiv` is not translated until Phase 1).
