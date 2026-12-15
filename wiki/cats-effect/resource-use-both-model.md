# Resource use, allocated, both, CE-0020 and CE-0145

> Sources: Cats Effect v3.7.1 (`Resource.scala:156-314`, `:388-397`, `:464-552`, `:826-993`, `:1229-1234`; `IO.scala:961-962`, `:1822`, `:2062-2064`, `:2152`, `:2161`; `SyncRef.scala:30`, `:65-73`; `GenSpawn.scala:476-498`); upstream commit `3af09e6d56` (PR #4630); own Phase 6 track Res work and scala-cli runs, 2026-11-10
> Raw: [Review batch 30 notes](../../raw/project-decisions/2026-12-15-review-batch-30-notes.md); [Track N5 audit](../../raw/project-decisions/2026-12-15-phase8-track-n5-audit.md); [Track N5 notes](../../raw/project-decisions/2026-12-15-phase8-track-n5-notes.md); [Review 9 R1 notes](../../raw/cats-effect/2026-11-15-review9-r1-notes.md); [Review batch 9 notes](../../raw/project-decisions/2026-11-15-review-batch-9-notes.md); [Decision 58 core notes](../../raw/cats-effect/2026-11-15-decision-58-core-notes.md); [Lib fields probe notes](../../raw/cats-effect/2026-11-14-lib-fields-probe-notes.md); [Review batch 6 notes](../../raw/project-decisions/2026-11-14-review-batch-6-notes.md); [Track Res notes](../../raw/cats-effect/2026-11-10-track-res-resource-notes.md); [Merge with track M](../../raw/cats-effect/2026-11-10-track-res-merge-m-notes.md); [Review batch 5 fixes](../../raw/cats-effect/2026-11-10-track-res-review5-fix-notes.md); [Harness privacy (decision 56)](../../raw/cats-effect/2026-11-14-harness-privacy-notes.md)

## Overview

Phase 6, batch 6.2, track Res. The model mirrors `Resource#fold`/`use`/`use_`/`useEval`, `allocated`, the application of `rel2`, and `Resource#both`, with `F = IO`. The difftest has three new format v2 ops. One property is refuted: `Resource#both` can skip the finalizers of one side (CE-0020). Three properties are `open` with smoke tests.

## Files

| File | Content |
|---|---|
| `Model/ResourceUse.lean` | `ULam` (namespace 20), `USrc` codes, `UEnv` (`REnv` + `resOf`), `foldLoop`, `useIO`, `allocatedIO`, `applyRelX` (`rel2`), `bothRes`, fixed twin `fixedBothRes`, dispatch `UEnv.toEnv` |
| `Model/ResourceUseExamples.lean` | 6 runs by `decide +kernel` (both, LIFO, allocated + release) |
| `Props/Phase6/HarnessPrivacy.lean` | (Removed 2026-11-15: no statement uses it after decision 58.) The shared harness-privacy module (decision 56): tokens, `tokFreeV`/`tokFreeIO`/`tokFreeR`, `UserPrivate` |
| `Props/Phase6/Resource.lean` | 4 statements; harness (`HLam`, log cell = token, `harness`, `envH`, `libH`), `MarkedMake`, `Private` |
| `Proofs/Phase6/PrivacyExamples.lean` | Regression `example`s: the forgeries of review batches 4-6 are rejected |
| `Proofs/Phase6/ResourceWitnessEnv.lean` | The witness environment `W` and its lemmas |
| `Proofs/Phase6/ResourceWitness.lean` | Satisfiability witnesses `use_sat`, `flat_sat` (with and without the parent) |
| `Proofs/Phase6/ResourceBoth.lean` | `bothReleasesBoth_refuted` (all hypotheses proven) |
| `Proofs/Phase6/ResourceBothFixed.lean` | `TwinChecks`: the fixed twin satisfies the conclusion on 120 schedules (kernel), v3.7.1 does not |
| `test/Phase6/ResourceSmoke.lean` | `#guard` smoke tests (about 15 min): hypotheses, forgeries, CE-0020 family, open statements, decision 41 |

## Mirror rules

- `fold` uses `F.bracketFull` = `IO.bracketFull`. So `use` puts each `Allocate` under the track G mirror, and inherits its CE-0005 order (the `use` closure is called inside `IO.defer`).
- A captured `Res` is a code; the caller gives `UEnv.resOf` (as `ioOf` of `Bracket`, `srcIO` of `Race`).
- A captured `IO` (`rel(ec)`, the `F[Unit]` of `allocated`, the sides of `F.both`) is a `USrc` code. `rel(ec)` keeps a view snapshot; the rebuild runs the same pure function on it.
- New release functions are `RelFn.user idx` with a `ULam` id. `UEnv.rx` runs them, and runs the `evalMap` lambda of `both` as a `Bind` function. The Phase 5 interpreter (`allocatedCase`, `Clo`) runs unchanged with `UEnv.rx`.
- `Ref` = `SyncRef`: `get` and `update` are one `Delay` thunk (one atomic model step).
- Limits: `fold` fuel as `allocatedCase`; nested `both` depth 8; both `rel(ec)` and `release(ec)` in one lambda see the same view.

## CE-0020

`both` stores each side's finalizers in a `Ref`. The release of `makeCase` runs `F.both(thisFin(ec), thatFin(ec))`. If one chain ends with an error (a release that raises), `GenSpawn#both` cancels the other fiber. That fiber is unmasked at the start of its chain (`F.unit >> fin(ec).guarantee(release(ec))`); if it has not started, it runs nothing. The other side's resources are never released.

- Lean: `bothReleasesBoth_refuted` (one schedule, `decide +kernel`): trace `[101, 2, 1]`, no `102`.
- Reproducer: 332 of 1,000 TestControl seeds; 306-360 of 20,000 default-runtime runs; same through `parTupled`; on 3.7.1, series/3.x and series/3.7.x.
- Fixed twin (decision 39, not CE code): run both chains with `attempt`, then re-raise. It satisfies the conclusion on the hypothesis-satisfying witness input for 120 schedules (kernel, `TwinChecks`) and 600 + 1,500 schedules (smoke `#guard`); 1,000 seeds (Scala). The reproducer prints `REPRODUCED` only if the fixed copy misses no release.
- Priority medium: a release that raises is common; the leak is silent.

## CE-0145

Phase 8, track N5. `allocatedCase` (`Resource.scala:464-531`) handles `Bind(Allocate(r), f)` at `:507-510`: `poll(continue(head(b), tail, rel2)).onCancel(...).onError(...)`. Scala evaluates the strict argument `head(b)` (the user's `flatMap`/`map` function) before `.onCancel`/`.onError` attach. If the function throws, the run loop turns the throw into an error of the enclosing `flatMap`, but no handler holds `rel2`: the release of `make` never runs.

- Reachable: `allocated`, `allocatedCase`, `Resource#attempt` (so `use` of an attempted resource), `Hotswap#swap`, `memoize`, `Resource.race`, `evalOn`, `onCancel`, `guaranteeCase`, `uncancelable`. `use`/`use_` go through `fold` (`:156-196`, `F.bracketFull`): they release. So do `Resource.raiseError` and `IO.raiseError` inside the function.
- Lean: `kernel.Resource.allocated.releaseOnError` (`Props/Phase8/ResourceThrow.lean`), refuted by `allocatedReleasesOnError_refuted` (`Proofs/Phase8/ResourceThrow.lean`; witness `make(pure 1, release emits 101).flatMap(throw 5)`: summary `errored 5`, output `[]`). The statement also has the success half (result `(w, fin)`, no release yet), so "always error" and "never return" fail it (`wrong_err`, `wrong_cancel`); a model that drops the bind (`wrong_skip`) fails it too.
- Fixed twin `allocated` over `allocatedCaseFixed` (`Model/ResourceFixed.lean`; upstream PR #4630 shape, `(poll(F.unit) >> continue(...))`: `>>` takes its argument by name, so `head(b)` runs inside the `flatMap`; the proof-only wrapper `AX` of the twin's `allocated` uses namespace 160): both halves hold on the witness (`fixed_throw_run`, `fixed_ret_run`).
- Reproducer `reproducers/CE-0145/Repro.scala`: 4 leaking public paths, 2 twins that release. Reproduced on v3.7.1 and series/3.x (3.7.1-89-de84c01). Not on series/3.7.x (3.7.1-15-2f94201): PR #4630 (fix of CE-0002) moved the call behind `poll(F.unit) >>` as a side effect; series/3.x does not have it.
- Priority medium: a throwing `map` after `make` is a plain bug in user code, but the leak is silent and `use` does not show it.

- Review batch 30 ([review](../../review/2026-12-15-review-batch-30.md)): `kernel.Resource.allocated.releaseOnError` **FAITHFUL** (refuted). The mirror covers the rows `allocated`, `allocatedCase`, `make`, `flatMap`. Pure acquire and emitting release are witness-class restrictions (acceptable for a refutation; a proven companion needs the general form). PR #4630 claim checked on the remote refs: on `series/3.7.x`, not on `series/3.x`. This section said `F.defer` for the twin before the review; corrected.

Other strict user calls (not filed): a leading `Pure` chain in `fold` (`:186-191`) and `allocatedCase` (`:518-523`) runs the function when `use`/`allocated` is called (no resource is pending). See the [track N5 audit](../../raw/project-decisions/2026-12-15-phase8-track-n5-audit.md).

## Properties

| Entry | Status | Note |
|---|---|---|
| `kernel.Resource.both.releaseOnce` | refuted | CE-0020 |
| `kernel.Resource.allocated.releaseOnError` | refuted | CE-0145 (Phase 8, track N5) |
| `kernel.Resource.use.releaseOnce` | open | decision 50 parent; witness `use_sat`; smoke 3 x 4 x 2 x 900 runs |
| `kernel.Resource.flatMap.releaseOrder` | open | counts and LIFO; witness `flat_sat`; smoke 24 x 900 runs |
| `kernel.Resource.eval.preservesCancelable` | open | decision 41; exact `EqvP` for 4 programs; over-masking `Eval` breaks it |

Why open: a proof for all programs needs a state invariant over `Step`/`SchedP` (the same gap as track G's `core.IO.bracket.releaseOnce`).

Test harness (decision 58, 2026-11-15; before: decision 56 `HarnessPrivacy`).
- The root is a harness: it first allocates the log cell (`Ref` 0, the token; no later cell can get id 0). Event closures (`markA`, `markT`) capture the token and append a tag to the log; they are not in `libH.ok`.
- Closure references are `Val.fn`; `WellFormed libH` holds user code to the available handles (`WF.avail`). The resource codes hold the token, so user code cannot build them. S1 is gone: user code may pass any value through.
- `Private` (review batch 8, S2): the Phase 5 `REnv.WellFormed` clauses for every non-harness `REnv` entry, and no such entry names a harness table entry (`Res.idx`).
- `libH.ok` = `ResourceUse.publicLib` (Bracket, Race, Timeout) and the public harness closures; `ULam`, `Clo` are internal.
- Review batch 9 R1 (fixed 2026-11-15): `REnv` table entries were data numbers, so a `USrc` source could run the harness release entry (`forge`). Now every table index is a `Val.fn` reference; harness entries are odd. Wrong-function tests: `Proofs/Phase6/ResourceWrongFunction.lean`. See [R1 notes](../../raw/cats-effect/2026-11-15-review9-r1-notes.md).
- History: `UserMarkersOnly` (batch 5: forgery through `ULam.allocFn`), `NoForge` with an escape clause (batch 6: clock forgery) were HOLLOW. The forgeries are regression `example`s now.

**Review batch 5 (2026-11-10):** `UserMarkersOnly` is forgeable. `usesId` does not look into library closure fields, so user code can run a marker through `ULam.allocFn (.user m)` and `WellFormed` accepts it. So `use.releaseOnce` and `flatMap.releaseOrder` are false for every implementation (HOLLOW), and CE-0020 is HOLLOW as registered (the bug and its witness are real; a correct `both` also refutes the statement). Fix: harness-only markers (decision 54). `eval.preservesCancelable` is FAITHFUL as a statement. See [review batch 5](../../review/2026-11-10-review-batch-5.md).

**Review batch 6 (2026-11-14): still HOLLOW** (`use.releaseOnce`, `flatMap.releaseOrder`; CE-0020 as registered). The deep scan closes the `ULam.allocFn` forgery, but the `NoForge` escape clause ("a result may mention a name if its argument does") lets user code use a number from the runtime: `IO.sleep 6 >> IO.realTime` gives `.nat 6`, the marker id `2 * mR`, and a user function then runs the marker. Fix: `NoForge` without the escape clause (the library gives no harness name to user code). Inventory rows `fold`, `use`, `both` should be `todo` until CE-0020 passes. See [review batch 6](../../review/2026-11-14-review-batch-6.md).

**Review batch 9 (2026-11-15): still HOLLOW** (`use.releaseOnce`, `flatMap.releaseOrder`; CE-0020 as registered). `WF.avail` is sound for closure references, but `REnv` table indices are still data numbers (`RelFn.const k a`, `AllocFn.make a r`, stack frames). `srcU` rebuilds a `USrc` code and applies `RelFn.const k` as `U.r.release k`. So the public `Bracket` leaf `constThis (Src.ext (USrc.relApp (RelFn.const relA ()) () ()))`, which holds no handle, runs the harness release program and logs `tagRA` (R1). The three statements are false for every implementation, also the fixed twin. Fix: make `REnv` references (or `USrc` codes) capabilities, as decision 58 did for closures. See [review batch 9](../../review/2026-11-15-review-batch-9.md).

Inventory: `both`, `use`, `fold`, `makeCase`, `evalMap` are `todo` until CE-0020 passes review (decision 56).

**Fields probe check (2026-11-14; removed by decision 58):** `Proofs/Phase6/LibFieldsResourceUse.lean` checks `ResourceUse.lib` by running the real dispatcher on ~520 probe samples. It found two defects, both fixed: (1) `fnFields` missed the ids in `USrc` source codes of `Bracket` and `Race`/`Timeout` closures (fix: `srcCodeIds`); (2) `uDisp` sent `Timeout` closures (`IO.never` of `Race.constNever`) to user code (fix: `tlamOf?`). Limit: function ids in argument values (the `rel` of `(b, rel)`) are not followed by `WellFormed`. See [probe notes](../../raw/cats-effect/2026-11-14-lib-fields-probe-notes.md).

## Difftest (format v2)

Ops `rUse`, `rAllocated`, `rBoth` ([format](../methodology/difftest-program-format.md)). Fixed cases `cases/resuse.jsonl` (228, all agree; case `res-both-relfail-sched5-1` shows CE-0020 on both sides). `opcount.py` seeds 21-23, 240,000 cases, all agree: rUse 87,130, rAllocated 51,777, rBoth 54,462 agreeing cases. Decision 58 (2026-11-15, `Val.fn`): seeds 51-53 (all ops) 60,000 cases and seeds 61-64 (Resource ops boosted) 195,000 cases, all agree; rUse 117,382, rAllocated 87,564, rBoth 52,386 agreeing cases. After the merge with track M the default weights are `rUse` 0.5, `rAllocated` 0.4, `tpl_resBoth` 0.5, `res_both` 2.0 (so `race` keeps its 5 % selftest minimum).

Track N5 (CE-0145): op `rThrow` (a throwing `flatMap` function). `opcount.py` seeds 161-163, 51,000 cases with `tpl_resThrow` boosted 33×, all agree: rThrow 44,511, rUse 23,997, allocatedCase 18,573, rAllocated 14,852, rBoth 9,620 agreeing cases. Fixed cases `cases/resthrow.jsonl` (`gen_resthrow.py`, 56; the 28 replay cases agree; the real library leaks on every `allocatedCase`/`allocated` case and releases on `use`/`both`, as the model). A mutation (Scala `rThrow` as `Resource.raiseError`) gives many mismatches, so the op sees the leak. After these runs `res_make_done` makes the acquire before the throw always complete (a blocking acquire never reached the throw and pushed the self-test's blocked share over 25 %); confirmation run with the final generator (seeds 171-173): 18,000 cases, all agree (rThrow 15,776).

## See Also

- [Resource model and CE-0002](resource-model.md)
- [guarantee and bracket model, CE-0005](bracket-model.md)
- [race, both and fiber leaks](race-both-model.md)
- [Bug history](bug-history.md)
- [IOLocal model and CE-0144](iolocal-model.md)
- [Phase 8 search](../methodology/phase8-search.md)
- [Difftest program format](../methodology/difftest-program-format.md)
- [Outcome sets, Eqv and the IO laws](../semantics/outcome-equivalence.md)
