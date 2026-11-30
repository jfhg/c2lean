# Template: proving theorems about the machine

The qsort, dijkstra, and XTEA proofs are the same proof with different
arithmetic. This file is the distilled pattern.

## The one-line idea

> Never evaluate `runModule`. Build a **`Reach` derivation** — a step chain
> whose shape *is* the execution trace — and convert it once at the end with
> `Reach.runM`. Every state fact (slot contents, address inequalities, frame
> bounds) travels as a **hypothesis**, never inside the machine term. The only
> mathematically hard part is re-establishing the **loop invariant** after one
> iteration; everything else is `simp` + `omega`.

Why: kernel whnf on `runModule` terms with loops diverges, and `beq`/`ite` on
symbolic addresses get stuck. Both problems vanish when each step is justified
by a lemma (`Reach.step_i`, `Reach.br_t`, …) with the stuck parts already
rewritten away by the fact hypotheses.

## The layers

| layer | what | where |
|---|---|---|
| 0. machine interface | `Reach`, `Reach.bind/trans/runM`, `runModule_mono_val`, `runModule_val_unique` | `C2Lean/Proof/Reach.lean` |
| 1. stepping | `nrmF`-family (parameterized), `stepOneX`, `srun`/`srunF`/`covers` (Safe32); corpus-calibrated: `nrm`/`runI`/`brn`/`runQ` (qsort), `dnrm`-family (dijkstra) | `C2Lean/Proof/Reach.lean`, `C2Lean/Proof/SReach.lean`; `QsortTactics.lean`, `DijInfra.lean` |
| 2. per-loop lemmas | one iteration + exit, continuation-passing | `Qsort.lean` `inner1/inner2/outer`, `DijLoops.lean` `init_loop/relax_loop`, XTEA `rEnc_i/rDec_i` |
| 3. call/return lemmas | step the `callv`, splice the callee lemma, continue at `Cont.retTo` | `Qsort.lean` `swap_call/partition_call/qs_call` |
| 4. bridge lemmas | memory segment ↔ mathematical list (`segL/segN`, `relaxV`) | per corpus |
| 5. assembly | `Reach.runM` → fuel/result witnesses → spec conjuncts | `Qsort.lean` `qsort_spec`, `DijMain.lean` |

## Loop lemma schema (the heart)

Every loop proof — qsort's three loops, dijkstra's three loops, XTEA's
fixed-count rounds — has exactly this shape.

**Statement.** Fix the frame base `N` and all global side conditions as
top-level hypotheses (`2147483648 ≤ N` — frames start at `FRAME0` — array
bounds, value ranges). Then:

```lean
theorem the_loop {fixed} (sideconds) :
    ∀ counter E M prev, variant_rel →        -- e.g. `pv - iv = n`
      EnvFacts E →                           -- conjunction of `Env.get E "k" = …`
      MemFacts M →                           -- conjunction of `M.get (…) = …`
      Invariant M →                          -- the math: what the loop has achieved so far
      FrameCond M →                          -- cells outside the frame unchanged
      (∀ E' M', facts' → Invariant' →        -- CONTINUATION: exit state ⇒ goal
         Reach projectM (blkCfg fn F "exitblk" … E' M' k) D) →
      Reach projectM (blkCfg fn F "head" prev E M k) D
```

**Proof.**

```lean
intro n
induction n using Nat.strongRecOn with
| ind n ih =>
intro counter E M prev hvar hE hM hinv hfr hk
obtain ⟨e4, e5, …⟩ := hE                 -- split fact conjunctions once, use as simp lemmas
obtain ⟨s6, s7, …⟩ := hM
run [facts]                              -- step the block head to the branch
by_cases hc : <branch condition as a Prop about M.get …>
· brn [facts, hc]                        -- take the loop branch
  run [facts, hc]                        -- step the body
  refine ih _ (by omega) counter' E' M' _ rfl ?hvar' ?hE' ?hM' ?hinv' ?hfr' ?hk
  --  hE' hM' : `nrm [facts]` closes slot facts mechanically
  --  hinv'   : THE MATH — re-establish the invariant for the next state
  --  hfr'    : frame bookkeeping, `nrm` + `omega`
  --  hk      : pass the continuation through, often `exact hk …`
· brn [facts, hc]                        -- take the exit branch
  have hcounter : counter = bound := by omega
  subst hcounter
  exact hk _ M (by nrm [facts]) hM hinv hfr   -- discharge the continuation
```

Rules of thumb, learned the hard way:

- **Fuel witnesses are written `1 + n`**, never `n + 1` (`Nat.add` recurses on
  the second argument; `1 + n` is the stuck form that matches).
- Branch conditions are `by_cases`-ed as **Props about `M.get`**, then fed to
  `brn`/`brt` as facts — the machine's `beq` on symbolic addresses is stuck
  until the case split rewrites it.
- After `Mem.set M a v`, re-proving every slot fact is `nrm`'s job
  (`Mem.get_set_eq'/get_set_ne'` + `omega` side conditions). Never do it by
  hand; if `nrm` fails, a needed address inequality is missing from the
  hypotheses — add it, don't work around it.
- The exit branch must show the loop counter equals the bound (`omega` +
  `subst`), then hand the continuation everything it asked for.
- A recursive call is just another continuation hypothesis: `qs_call` takes
  `hD` about the post-return config, exactly like a loop exit takes `hk`.

## Call lemma schema

```lean
theorem f_call {…} (hret : ∀ m' next, frame_facts → post m' →
    Reach projectM (blkCfg fn F "retlbl" prev e m' k) D) :
    Reach projectM (blkCfg fn F "calllbl" prev e m k) D := by
  refine Reach.step _ _ _ rfl (Reach.trans (callee_lemma …) ?_)
  Reach.step _ _ _ rfl
  exact hret …
```

`Reach.trans` glues "reach the callee's exit" to "from there, reach D".

## Straight-line functions

No `Reach` needed at all — the run reduces by `rfl`/`simp` (see
`Twice.lean`, `Swap.lean`): `refine ⟨fuel, _, _, rfl, ?_⟩` then `simp` with the
function unfold + `Mem.get_set_same/other` + pre-proved address inequalities
(`simp` cannot call `omega` for side conditions, so state them as `have`s).

## Fixed-trip-count loops (XTEA)

When the trip count is a literal (32 rounds), skip induction: prove **one
symbolic round lemma** (`enc_round`) with a `hcont` continuation hypothesis,
then apply it 32 times. Same schema, `n = 32` unrolled. Do NOT build one
nested-hole chain through all rounds — the elaborator OOMs (quadratic proof
term, ~11 GB observed).

## Tactics

- `nrm [facts]` / `runI` / `brn` / `brt` / `run` — qsort-calibrated sets.
- `dnrm` & co — dijkstra-calibrated (see `DijInfra.lean` header).
- **`nrmF [corpus] [facts]` / `runIF` / `brnF` / `brtF` / `runF`** — the
  corpus set is an explicit first argument list, so new corpora need no
  duplication. Corpus list = the function unfolds of the function under proof
  plus the word-arithmetic lemmas its side goals need:
  - qsort: `[swapF, partitionF, quickSortF, sortF, w32_add, Int.reduceLT,
    Nat.reduceLT, Nat.reduceBEq, decide_eq_true_eq]`
  - dijkstra: `[minDistanceF, dijkstraF, w32_add', w32_mul, beq_iff_eq]`
  - xtea: `[xteaF, encryptF, decryptF, w32_idem, w32_idem_add, w32_idem_sub,
    w32_add_sub, hD31, hDD, Int.reduceAdd, Int.reduceSub, Nat.reduceMod,
    Nat.reduceMul, Nat.zero_add, Int.reduceMul, w32_nat_add]`

## Checklist for a new function `f`

1. **Calibrate first.** Write the concrete-input theorems (MCJIT or
   `native_decide`) *before* the general proof — and a counterexample file if
   the naive spec is false (`DijCounter.lean` is the model). Frame
   disjointness is load-bearing, but structural now: frames start at
   `FRAME0`, and every `valid` caller region lies below it.
2. Read `fF` in `examples/build/Gen/<Prog>.lean`; note block labels,
   which blocks branch, which slots hold which loop counters.
3. Define the state predicates: `FEnv` (slot ↔ address map as a conjunction),
   `FMem` (parameter slots' contents), the invariant, the frame condition.
4. Bridge lemmas: memory segment ↔ `List` (`segL/segN` pattern) if the spec
   talks about arrays.
5. One lemma per loop, per the schema above. One lemma per call site.
6. Assemble: `Reach.runM` gives `⟨n, d, hd, hrun⟩`; the fuel witness is
   `1 + n`; `hd` gives the exit config, from which the spec's `ensures`
   conjuncts are read off with `nrm`.
7. `collectAxioms` must show only `propext, Classical.choice, Quot.sound`
   (the audit enforces this; `native_decide` is banned in `*_cspec`).

## What is mechanical vs. what is human

Mechanical (tactics already do it): stepping through blocks, re-proving slot
facts after stores, address-inequality side conditions, branch case splits,
fuel arithmetic.

Human (the actual verification work): the loop invariant and its
re-establishment (`hinv'`), the bridge lemmas connecting memory cells to the
mathematical objects in the spec, and the calibration/counterexample work that
tells you the spec is the right spec.

## The `-O1` shape: register loops

At `-O1` (marker `//@ optimize O1;`), mem2reg moves loop state into phi
nodes. This changes the proof shape qualitatively — see `Sum.lean` and
`Xtea.lean` for the two worked examples.

- Loop state lives in registers, not slots. The invariant is a set of
  `E.get "r" = <math>` facts about the phi registers; there is no frame,
  no `FEnv`/`FMem`, and no store-tracking inside the loop.
- Stepping a phi header reduces with the corpus lemmas `evPhi` plus
  `List.lookup` reductions; pass the phi facts to the branch tactics
  (`xbrt [hphi]`) so the branch condition fires.
- `-O1` corpora need arithmetic normalization in the simp set that the
  `-O0` proofs never needed: `Nat.zero_add` (gep emits `index + base`),
  `Nat.reduceMul`, `Int.reduceGT/Int.reduceLT`, `Nat.reduceLT`,
  `beq_iff_eq`, `Int.add_zero`, `Int.zero_add`. `omega` treats
  `m₀.get (0 + c_a)` and `m₀.get c_a` as different atoms; normalize in
  `nrmF`, not in `omega`.
- Prove loop lemmas by induction on the *remaining trip count*
  `t = N - i` (or strong induction on it). Exit case `i = N-1` splits
  with `by_cases hex : i = N-1; subst hex`; the branch condition after
  stepping reduces to a concrete comparison on the phi counter.

## Traps found building the XTEA proof

- **Never put `E'.get "r" = E.get "r"` (lookups on the loop's own stepped
  env) inside a `∀`-quantified continuation hypothesis.** Checking the
  induction application against it forces whnf of the stepped env term
  for every register: one application went from 20 s to 9 min. Pass the
  *concrete* value as a parameter (`a0 : Nat`, hypothesis
  `E.get "0" = a0`) and require `E'.get "0" = a0` in the continuation;
  the fallthrough side goals then close by plain `xnrm`.
- **Literal bridges for `w32` arithmetic.** `Int.reduceMul` does not fire
  on `(1 : Int) * DD`-style cast products, and `decide`/whnf on
  `w32`-sized `Int.emod` can hit the recursion limit. State bridge
  lemmas (`hD31 : 683130215 = w32 (31 * DD)`, `hS1`, `hT1`) and prove
  them through `w32_eq_of_emod_eq` + `decide` on the `Int` congruence,
  or `show` + `w32_nat`. Avoid `congr 1` on `w32` terms entirely.
- **`rw` picks the first match.** `rw [encState_succ]` on a goal with
  `encState 31` and `encState 32` instantiated `i := 30` at the first
  site. Instantiate explicitly: `rw [encState_succ k0 k1 k2 k3 v0 v1 31]`.
- **`exact` needs defeq, and defeq sees unreduced `x + 0`.** When a
  register fact is stated with the mathematical function (`F x 0 k0 k1`)
  but the machine emits the unfolded form, `exact` can fail where
  `rw [← lemma]` followed by the stepping tactic succeeds.
- **Blocks that reload from memory** (XTEA's block 37 reloads the key
  after storing the ciphertext) need a memory-agreement fact
  (`M' = M`, discharged by `rfl` because the loop is pure) in the
  continuation hypothesis, plus address facts for every pointer register
  the block reads (`v`, `v+4`, `k`, `k+4`, `k+8`, `k+12`).
