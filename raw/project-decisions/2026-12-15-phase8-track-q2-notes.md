# Phase 8 batch 8.7, track Q2: queue decoder, child segments (2026-12-15)

Source: own work of the track Q2 agent. Lean modules `CatsEffectInLean/Proofs/Phase8/QueueDec.lean`
(light, default target) and `CatsEffectInLean/Proofs/Phase8/QueueChild.lean` (heavy: `import Lean`;
`HeavyProofs`, `heavyModules`).

## Result

- Abstract queue decoder: the queue object is a free id `o` with two hypotheses (`QueueDec.DecQ o k cap s`:
  `Obj.ofId? o = some (.abs k cap s)` and `famOf o = some .abs`). `msym_run` already rewrites a stuck
  subterm `b` with a hypothesis `b = r` of the goal, so no change of `SymRun.Ctx` was needed.
  `QueueDec.decQ_objId` proves the hypotheses for the real object `objId k cap s` for every `k`,
  `cap`, `s`; `decS_syncObjId` does the same for `Synchronous`. No decoder copy.
- Free-capacity probe (review batch 26: commit it): `QueueChild.probe_offer_cap1` (`boundedConc 1`,
  real object id) and `probe_offer_cap` (any `cap > 0`, real object id, by `offer_room` and
  `decQ_objId`). Whole module: 48 s, 1.7 GB (the track Q continuation run: 33 GB, not finished).
- Child segments (`MChain` of `MStep`s, free frame: resume tag, callbacks, fiber table, heap except
  `refs`; free `cap`, free contents `q`, free size field `n`): `offer_room`, `tryOffer_room` (any
  kind), `tryOffer_full_bounded`, `offer_full_dropping`, `tryOffer_full_dropping`,
  `offer_full_circular`, `tryOffer_full_circular`, `take_some`, `tryTake_some`, `tryTake_none`,
  `size_op`; blocking: `offer_full_bounded_blocks`, `take_empty_blocks` (the child ends suspended,
  `out` has only the events before the block, the ready list is unchanged).
- Not done (row `std.Queue.Concurrent.seqSpec` stays open): end of script (child `done` runs the
  join callback; `msym_run` says "the state depends on the counters" at that step, so it needs a
  direct `step` computation), `cede` (`goodRes_of_mCStep`), the `Synchronous` segments, the root
  join paths where the child finishes during the join (child done before `joinReg`: `Right(outcome)`;
  between `joinReg` and `contGet`: the cell holds the value), the root drain loop (induction on the
  contents), the coupling invariant and the `MultiFiber.Spec` instance.

## Findings (Lean)

- A `rw`/`unfold` proof of `famOf (objId k cap s) = some .abs` with a free `cap` used more than 13 GB:
  at `theorem` the kernel compares the unfolded `famOf` match with the goal by lazy delta and
  evaluates `Obj.ofId? (objId ...)`, that is the pairing arithmetic of `valToNat`. Fix: prove
  `famOf o = some .abs` from `Obj.ofId? o = some ...` for a free `o` (`famOf_of_abs`), then
  instantiate. `Obj.ofId? (objId k cap s)` itself is fine with `rw` (`isLibId_lib`,
  `cloOfId_libFn`, `ofCloVal_cloVal`), but `QueueConcurrent.ns` must be unfolded before `rfl`.
- An explicit `msym_run` target `scriptIO o 0 rest` never matches: the run reaches the kernel form
  (`List.rec ... rest`), the target normalizes to another term. Fix: run to a metavariable for the
  exact number of steps (`chain_eq`), then `cases rest <;> rfl`. Plain `rfl` fails: the structural
  recursion of `scriptIO` (via `brecOn`) and the plain `List.rec` are not definitionally equal for
  a free `rest`.
- A state with contents `a :: q` blocks the run: the kernel unfolds `unlistV (listV (a :: q))` by
  structural recursion before a `simp` lemma can match. Fix: a free state value `sv` with the
  hypothesis `St.ofVal? sv = some {...}`, then instantiate with `st_ofVal_stQ`.
- The step count of each segment is found by a run with a large `n`: the error "step k does not
  continue ... List.rec major rest" gives `k`.
- Heavy module memory: every run under `systemd-run --user --scope -p MemoryMax=...`; the largest
  was 1.75 GB. One run of the first `famOf_objId` proof reached 13 GB before it was stopped by PID.
