# Review batch 35 (2026-12-16): Phase 8 batch 8.15 gate (tracks Q10 and N10)

Reviewer: independent agent. It did not write the code. It read the diff `95a3a5d..7e1ec65`: `Registry.lean`, `RegistryHeavy.lean`, `lakefile.lean`, `Props/Phase7/Queue.lean` (diff, `twinPairs`, `SameResults`, `twinSeq`, `twinSeqOrdinary`), `P8/QueueTwinSeqFinite.lean`, `P8/QueueTwinSeqOrdinary.lean` (`sameResults_of`, `twinSeqOrdinary_proven`), `Props/Phase8/FinalizerThrowRaise.lean`, `P8/FinalizerThrowRaise.lean`, `Model/Bracket.lean` (`andThen`, `callFn`, `call` cases `gcBody`, `gcOnError`, `gcTap`; `guaranteeCaseIO`, `reportIO`; not changed in the range), `Std/HotswapFixedSwap.lean`, `Std/Hotswap.lean` (`swapIO`, `hswapIO`, `clearIO`, `guardedSurroundIO`, `HL.swapBody`, `HL.swapK`, `HL.fmBody`; not changed in the range), `P8/HotswapSwapOwnFixed.lean`, `P8/HotswapSwapOwnFixedCommon.lean`, `P8/HotswapSwapOwnRuns/R_fix_ref.lean` (structure), `bugs/CE-0160.yaml`, `bugs/CE-0149.yaml` (diff), `reproducers/CE-0160/Repro.scala`, `inventory/inventory.csv` (diff), the raw notes of tracks Q10 and N10, decisions 101–102, the wiki changes, and the Scala source at `v3.7.1` and `v3.6.4` (`git -C ~/Projects/cats-effect show <tag>:<path>`; HEAD of that checkout not changed). It did not run a build, Lean, a test, sbt, scala-cli or the difftest. Read-only commands only: `git log`/`git diff`/`git show`/`git fetch`, `grep`, a Python count of the registries and the inventory; `gh run list` on this repository; `gh search issues` and `gh issue view` (read only) on `typelevel/cats-effect`.
Reviewed commit: `7e1ec65`. Range: `95a3a5d..7e1ec65` (track Q10 `936a07c`, `018731d`, `18a6e78`; track N10 `aaa754e`; merge `7e1ec65`).
Rubric: `AGENTS.md` sections 5 and 6 (MIRROR, PROPERTY, SETTLED, wrong-function test; when unsure, the answer is no); decisions 27, 53, 55, 58, 101, 102; review batch 34 (conditions C1–C2, notes N1, N3, N5).
Abbreviations: `IO` = `core/shared/src/main/scala/cats/effect/IO.scala`, `K/MC` = `kernel/shared/src/main/scala/cats/effect/kernel/MonadCancel.scala`, `Q` = `std/shared/src/main/scala/cats/effect/std/Queue.scala`, `HS` = `std/shared/src/main/scala/cats/effect/std/Hotswap.scala`, `NH` = `std/shared/src/main/scala/cats/effect/std/NonEmptyHotswap.scala`, `P8` = `CatsEffectInLean/Proofs/Phase8/`.

## Summary

| # | Entry | Status | MIRROR | PROPERTY | SETTLED | Wrong function | Verdict |
|---|---|---|---|---|---|---|---|
| 1 | `std.Queue.twinSeq.finite` (new) | proven | yes (Q6/Q7 mirrors and the `twinSeq` harness unchanged) | yes (all quantifiers of `twinSeq` for the two pairs; no bound) | yes by reading (type exact; CI pending: C1) | a side that drops or changes one trace value breaks it; "always block" excluded by the seqSpec rows | **FAITHFUL** |
| 2 | `core.IO.guaranteeCase.finalizerErrorKeepsPrimary` (new) | refuted (CE-0160) | yes for `guaranteeCase` (`IO:523-530`, `:605-606`, variant 0 unchanged); `bracketCase` in `rows` is not run by the statement (N2) | yes (`IO:527` with `40a7dde791`/`4764d05e48`, #1494, the `IO#bracket` Scaladoc example `IO:305-326`; see N1) | yes by reading (exact outcome sets by `decide +kernel`; record; reproducer) | witness `raise_sat`; the kernel default swallows `t` (`kernel_raise_outcomes`) | **FAITHFUL** |
| 3 | `std.Hotswap.swapReturnsOwn` (CE-0149 fixed twin, review 34 N3) | refuted | variant 51 = the one-lock `swap` of `v3.6.4` on the `Option` state; variant 0 unchanged | unchanged | unchanged; the fixed-twin runs are evidence, not a registered row | variant 51 meets the conclusion on both refuting runs; variant 0 breaks it on the same runs | **FAITHFUL** (stays) |

This batch: 2 new rows judged: 2 FAITHFUL (1 proven, 1 refuted). 1 earlier row re-checked after a change: stays FAITHFUL.
Audit (recounted from both registries, `{ id :=` and `status :=`): **133 entries, 11 proven, 29 refuted, 93 open** (`Registry.lean` 112: 2/22/88; `RegistryHeavy.lean` 21: 9/7/5). Matches the expected count (review 34: 131/10/28/93; +1 proven `std.Queue.twinSeq.finite`; +1 refuted `core.IO.guaranteeCase.finalizerErrorKeepsPrimary`).
Inventory: 3255 rows (1863 excluded, 1305 todo, 87 modelled), no status change. 17 rows got a new entry id in their last column (15 Queue rows, all `todo`, name `std.Queue.twinSeq.finite`; `core.IO.guaranteeCase` (`todo`) and `core.IO.bracketCase` (`modelled`) name `core.IO.guaranteeCase.finalizerErrorKeepsPrimary`).
New bug record: CE-0160. Blockers: none. Gate batch 8.15: **PASS on conditions C1, C2** (section 6).

---

## 1. Track Q10: `std.Queue.twinSeq.finite` (proven)

### MIRROR

- The property uses the `twinSeq` harness (`runs`, `SameResults`) of `Props/Phase7/Queue.lean`. The diff of that file only adds `twinPairsFinite` and `twinSeqFinite`; no existing definition changed. The Q6/Q7 mirrors (`Std/QueueConcurrent*`, `Std/QueueAsync*`, `Std/QueueFactory`) did not change.
- `twinPairsFinite cap` = `[(.boundedConc cap, .bounded cap), (.droppingConc cap, .dropping cap)]` = the first two elements of `twinPairs cap` (`Props/Phase7/Queue.lean:570-571`).
- Citations at `v3.7.1` checked: `Q:74-91` (`bounded`), `:93-99` (`boundedForConcurrent`), `:108-115`, `:196-210` (`dropping`, `droppingForConcurrent`). Answer: **yes**.

### PROPERTY

- Statement: `∀ cap, 2 ≤ cap → cap < asyncLimit → ∀ p ∈ twinPairsFinite cap, ∀ s, SameResults p.1 p.2 s ∧ SameResults p.2 p.1 s`. This is `twinSeq` (`:579-581`) with `twinPairs` replaced by its first two elements. Every cap in the range, every script, every schedule (inside `runs`), both directions. No new hypothesis; the `intMax` bound of `twinSeqOrdinary` is gone.
- The row is not a weakening of `twinSeq`: `twinSeq` stays `open` (the unbounded pair with more than `intMax` adds). It is the row that review 34 N1 asked for: for the bounded and dropping pairs, scripts with more than 2^31 adds can run on the real library (with takes between them), and this row covers them. Review 34 N1 is closed. Answer: **yes**.

### SETTLED

- `twinSeqFinite_proven : twinSeqFinite`: the type is exactly the registered `prop`. The two cases are copies of the first two cases of `twinSeqOrdinary_proven` (`P8/QueueTwinSeqOrdinary.lean`), character for character except the missing `hs`. Those cases never used `hs`: the bounded case gets `he` from `ruleOf (.bounded cap) = .block cap` (`cap ≠ 0`, `omega`) and `rfl`; the dropping case gets `he` by `rfl`. `concQQ _ s hck`, `asyncQQ _ s hak`, `concProgress _ s hck`, `asyncProgress _ s hak` take no bound. `sameResults_of` needs only `ha`, `hb`, `he`. Sound by reading.
- No forbidden construct in any changed or new Lean file (`grep`: no `sorry`, `admit`, `native_decide`, `bv_decide`, `ofReduceBool`, `axiom`, `implemented_by`, `extern`, `skipKernelTC`, `partial def`, `notation`).
- Wiring: `QueueTwinSeqFinite` is a `HeavyProofs` root (`lakefile.lean`) and in `heavyModules`. The track ran `scripts/check_heavy_module.sh` on 29 modules (exit 0; copied, not re-run). CI has not built it: C1.
- Real library (copied, not re-run): 55212/55212 pairs agree under FIFO, `TestControl` (3 seeds) and the default runtime, v3.7.1 and series/3.x. The long scripts reach about 10^5 adds, not 2^31; the proof covers all scripts. Answer: **yes** (by reading; C1).

### Wrong-function test

- As for `twinSeqOrdinary` (review 34): `SameResults` asks for an equal summary and an equal `out`. A side that drops, adds, changes or reorders one trace value breaks the statement. A pair where both sides always block meets it, but fails `concSeqSpec_proven`/`asyncSeqSpec_proven`. **pass**.

Verdict entry 1: **FAITHFUL** (proven).

### Inventory

- The 15 rows that name the new entry are on the code path of the two pairs: `std.Queue.bounded`, `std.Queue.dropping`, `AbstractQueue.{offer,tryOffer,take,tryTake,size}`, `BaseBoundedAsyncQueue.{take,tryTake,size}`, `BoundedAsyncQueue.{offer,tryOffer,unsafeTryOffer}`, `DroppingAsyncQueue.{offer,tryOffer}`. The private helpers `boundedForConcurrent`, `droppingForConcurrent`, `BoundedQueue/DroppingQueue.on*NoCapacity` are `excluded` (`internal:`, modelled as part of the public caller): correct. All 15 rows stay `todo`, as for `twinSeq.ordinary` in review 34 (no status change; information only).

## 2. Track N10: `core.IO.guaranteeCase.finalizerErrorKeepsPrimary` (refuted, CE-0160)

### MIRROR

- `IO#guaranteeCase` at `v3.7.1` (`IO:523-530`): `IO.uncancelable { poll => val finalized = poll(this).onCancel(finalizer(Outcome.canceled)); val onError = { case e => finalizer(Outcome.errored(e)).reportError }; finalized.onError(onError).flatTap(a => finalizer(Outcome.succeeded(IO.pure(a)))) }`. `onError(pf)` (`IO:605-606`) = `handleErrorWith(t => pf.applyOrElse(t, _ => IO.unit) *> IO.raiseError(t))`. `reportError` (`IO:967-972`) = `handleErrorWith(t => IO.executionContext.flatMap(ec => IO(ec.reportFailure(t))))`.
- `Model/Bracket.lean` did not change in the range (last commits `e866a43`, `8bbef2d`). `guaranteeCaseIO src k = .uncancelable (gcBody src k).fn`. `gcBody` on `.poll m p` calls `callFn … k .ocCanceled` at once (the eager `finalizer(Outcome.canceled)` of `IO:525`) and builds `flatMap (handleErrorWith (onCancel (poll src) fc) gcOnError) gcTap`. `gcOnError k` on `.err t` calls `callFn … k (.ocErrored t)` when the handler runs and builds `flatMap (reportIO fe) (raiseK t)` (`pf(t) *> IO.raiseError(t)` with `pf` folded in). `andThen` passes a `.throw` of the user call through as a throw of the closure. So a throw of the user function is a throw of the `handleErrorWith` function, as in Scala. The author's claim "the model did not change" is correct.
- `bracketCase` (`IO:370-371`, `bracketFull` `IO:1826-1830`) reaches `guaranteeCase` through `IO.defer(poll(use(a))).guaranteeCase(release(a, _))`, and the model has `bracketCaseIO` with the same shape. But the statement only runs `guaranteeCaseIO (.ext s) k`. The `rows` field lists `core.IO.bracketCase` too (N2). The reproducer covers `bracketCase` (cases C, D). This does not change the verdict of the `guaranteeCase` row. Answer: **yes**.

### PROPERTY

- Promise, three sources at `v3.7.1`:
  1. `IO:527` `finalizer(Outcome.errored(e)).reportError` with commit `40a7dde791` (2024-08-22, first in `v3.6.0-RC1`): "if the onError callback raises any error, We'll report that error and then re-raise the original error"; and `4764d05e48` "Use reportError when applicable" (PR #4121).
  2. Issue #1494 (2020, read with `gh issue view`): for `F.guaranteeCase(F.raiseError(e1), F.raiseError(e2))`, "e1 is raised, e2 is side-channel reported", "consistent with … Java's try-with-resources".
  3. The `IO#bracket` Scaladoc (`IO:305-326`), not cited by the track (N1): the example (use raises `foo`, release raises `bar`) says "the resulting `IO` will raise error `foo`, while the `bar` error gets reported on a side-channel … consistent with … Java's 'Try with resources'".
  And the twin: `IO` treats a throw in a user function like a raise. The Scaladoc of `flatMap` and `map` (`IO:464`, `:575`) says "Any exceptions thrown within the function will be caught and sequenced into the `IO`"; `IOSuite.scala:264-283` tests it for `map`, `flatMap`, `handleErrorWith` functions. In Java try-with-resources, a `close()` that throws is the normal case, and the primary exception is kept. So the source sentences, read in context, cover the throw form too.
- Against (N1): the same Scaladoc block starts with "'''NOTE on error handling''': in case both the `release` function and the `use` function throws, the error raised by `release` gets signaled" (`IO:305-306`, from the CE 2 port; last touched by the scalafmt commit `8c676357ef`). Read literally for a throw, this sentence describes the observed throw behaviour (E2 wins). It contradicts the example below it, the `reportError` commits and #1494. So the docs are not consistent, and `maybe_intended` must quote this sentence. It does not make the row HOLLOW: three later and more specific sources (the 2020 design issue, the 2024 commits, the example in the same block) say E1 is kept and E2 reported, and the sentence also names the `use` function "throws", where the example raises.
- Hypotheses:
  - `ioOf s = IO.raiseError(e1)`, non-fatal `e1`, `t`: the case that the `onError` handler serves. Valid.
  - `FailsWith` (throw `t` or return `IO.raiseError(t)`, no effects): the two forms of one failure. "No effects" only narrows the input class. For a refuted row, an extra hypothesis makes the statement weaker, so the refutation is stronger. Valid.
  - `CanceledProg` (the call on `Outcome.canceled` returns a program): not a documented precondition. It removes the eager-throw case of `IO:525` (track N5 A4, N10 R2: a throw for `Canceled` fails every call, also a successful one). That is a different defect class. Without the hypothesis the statement is still false (even more easily), so the hypothesis does not hide a counterexample and does not assume away the case of this row (a failing source with a throwing `Errored` branch). For a refuted row this is acceptable; it isolates the cause. If a later track proves the fixed twin, this hypothesis must be revisited.
  - `WellFormed` (decision 27). Valid.
- Answer: **yes** (with N1).

### SETTLED

- `finalizerErrorKeepsPrimary_refuted : ¬ finalizerErrorKeepsPrimary`: the type is exactly the negation of the registered `prop`. The proof applies the statement to `env`, `ioOf`, `nat 0`, `k = 2` (throw form), `e1`, `e2`, with `env_lib`, `failsWith_throw`, `canceledProg 2`, two `wellFormed` facts (`progOK` by `decide +kernel`), and an outcome from `throw_outcomes` through `outcomesPList_sound`. The conclusion `summary = errored e1` meets `Errored(E2)`: contradiction by `simp`. Sound by reading.
- `throw_outcomes`, `raise_outcomes`, `kernel_raise_outcomes`, `fixed_*_outcomes` are `decide +kernel` (no `native_decide`) on `outcomesPList … 200`. The module is light (imported by `Registry.lean`), so `lake build --wfail` and the audit check it: C1.
- `env_opaque`, `calls`, `wellFormed`: the user code ignores the view and has no handles; `userR_ok`, `userR_rn` by cases. Correct by reading.
- Bug record `bugs/CE-0160.yaml`: all fields present. `priority` low; `likelihood` low ("rare in pure-FP code; side-effecting helpers before the `IO` is built"); `maybe_intended` "Possible", with the reasons for and against (Java `finally`, the kernel default agrees on the throw, old behaviour back to 3.5.7; against: #1494, the 2024 commits, `IOSuite`, #3609/#3610). Honest. Missing: the `IO:305-306` sentence (N1).
- Reachable through the public API: `IO#guaranteeCase`, `IO#bracketCase`, `IO#bracket` are public; a `PartialFunction` or `match` that throws in one branch is ordinary Scala. Throwing in a user function is not called undefined behaviour anywhere in the `v3.7.1` docs or Scaladoc (`git grep` of `docs/`); the `IO` Scaladoc promises the opposite (`IO:464`, `:575`).
- Reproducer: `reproducers/CE-0160/Repro.scala`, cases A–D, deterministic, own `ExecutionContext` with `reportFailure` captured, `evalOn(ec)` so `IO.executionContext` is `ec`. The verdict line is the last statement of `main`. Outputs (copied, not re-run): `REPRODUCED CE-0160` on v3.7.1, series/3.x, series/3.7.x, 3.6.3, 3.5.7. The condition is the throw-vs-raise asymmetry (A ≠ B or C ≠ D); the printed lines also show the property break directly (A: `Left(E2)`, nothing reported).
- Duplicates: the record lists 12 issue queries (0 results), wider queries with titles read, PR queries; related #1494, #1535, #3609, PR #4121. Reviewer queries (read only, 2026-12-16): "release error signaled", "guaranteeCase exception thrown", "finalizer throw instead of raiseError", "bracket release throws original error lost", "onError throw handler", "NOTE on error handling bracket", "bracket scaladoc release error", "suppressed exception bracket": 0 results each. No duplicate found.
- Consistency with earlier "not filed" decisions: track N8 row F, N5 A4 and N10 R2 were not filed with "IO and kernel agree". CE-0160 also has "IO and kernel agree on the throw" (`K/MC:365-372`; `SyncIO` uses it, probes K/K2). The difference that justifies filing CE-0160: an explicit, recent promise for this exact path (`reportError`, 2024) that a throw bypasses, while the eager `Canceled` call (A4, R2) contradicts no sentence. Review 32 already named N3 (`reportError`) as the right precedent for row F. Accepted.
- SyncIO addendum (R3): correct. `SyncIO` gets `guaranteeCase` from the kernel default (`syncForSyncIO … with MonadCancel.Uncancelable`, `SyncIO.scala:593`; no override), whose handler is `handleError(fin(Outcome.errored(e)))(_ => ())`: a throw of `fin` leaves the `onError` handler (E2 wins), a raise is swallowed (E1, no report; there is no runtime to report to). Same cause, so one record is right.
- Answer: **yes** (by reading; C1).

### Wrong-function test

- Witness `raise_sat`: the raise form meets every hypothesis and the conclusion (exact set `{Errored(E1), [E2]}`). So the statement is not false for every function.
- `kernel_raise_outcomes`: the kernel default `guaranteeCase` gives `{Errored(E1), []}` for the raise form, which breaks `t ∈ o.reports`. A `guaranteeCase` that never runs the finalizer reports nothing and breaks it too. So the statement is not true for every function. **pass**.

Verdict entry 2: **FAITHFUL** (refuted, CE-0160).

### Fixed twin (not Cats Effect code)

- `fixEnv` replaces only the `gcOnError k` closure by `flatMap (reportIO (flatMap (pure unit) fixFn)) (raiseK e)` = `IO.defer(finalizer(Outcome.errored(e))).reportError *> IO.raiseError(e)`, with `IO.defer(x)` as `IO.unit.flatMap(_ => x)`; `fixFn` (namespace 166) calls `callFn … k (.ocErrored e)`. Every other closure runs as the mirror. Both forms give `{Errored(E1), [E2]}`. This is the record's `possible_fix` and nothing else. Not compiled against the library: the record says so.

## 3. Track N10: CE-0149 fixed twin, variant 51 (review 34 N3)

- `v3.6.4` `HS:131-139` (read with `git show`): `F.uncancelable { poll => poll(next.allocated).flatMap { case (r, fin) => exclusive.mapK(poll).onCancel(Resource.eval(fin)).surround { swapFinalizer(Acquired(r, fin)).as(r) } } }`. One lock section; `.as(r)` inside it.
- `v3.7.1` `NH:121-129` (variant-0 `swapIO`): the same shape with `swapFinalizer(Acquired(r, fin))` and no `.as(r)`; `HS:109-113` adds `*> get.use(_.get.pure[F])`.
- Variant 51 (`Std/HotswapFixedSwap.lean`): `FL.swapBody` = `poll(allocated(someRes next)).flatMap(swapK)`; `FL.swapK` on `(Some(r), fin)` = `bracketFull(HL.ocAcq s m p fin, FL.useAs, HL.relK)`, which is `guardedSurroundIO` of variant 0 with the `use` function `useAs`; `FL.useAs` = `map(uncancelable(HL.fmBody st acq 0), _ => r)` = `swapFinalizer(Acquired(Some(r), fin)).as(r)` (`HD.swapFin st acq 0` of variant 0 is `uncancelable(fmBody st acq 0)`). This is the `v3.6.4` `swap` on the `Option` state of `v3.7.1` (`next.map(_.some)` as in `HS:112`). `fixCall?` takes method 0 (`swap`) of an `hobj` with `v = 51` only; `get`, `getOpt`, `clear` (`clearIO` maps `v ∉ {16, 50}` to 0), the factory and the finalizer run as variant 0.
- `Std/Hotswap.lean` did not change in the range (`git diff --stat`): variant 0 is unchanged.
- Runs: `runFix` uses `fenv = fixEnv (env P3 P3 P3 (fixEnv u))`, `P3`, fuel 900, `schOf (some 109)`, the inputs of `own_ref` and `own_clr`. `fix_ref_own`, `fix_clr_own` prove `OwnConcl` (the conclusion of `hsSwapOwnV` on one run) from the kernel facts `fix_*_halt`, `fix_*_log`, `fix_*_insts` (chunks by `decide +kernel`, composed by `eq_fin`). `own_ref_not`, `own_clr_not` show that variant 0 breaks `OwnConcl` on the same runs. The module header says that this is evidence for the cause, not a proof of `hsSwapOwnV 51`. Correct.
- Schedule search (`spikes/n10-probe/HsFixSched.lean`, compiled, copied, not re-run): k = 0..129, variant 0 breaks for k = 109..129, variant 51 never. One family of schedules (one preemption point); the note states this limit.
- Review 34 N3 is closed. Row `std.Hotswap.swapReturnsOwn` stays **FAITHFUL**. CI must build `HotswapSwapOwnFixed` with its runs (about 6 GB each): C1.

## 4. Q10 ranking and N10 search rows

### Q10 ranking (registry notes)

- `std.Dequeue.queueTwin`: "rank 1, not reachable in one track". Accurate. The Dequeue harness closures (`Props/Phase7/Dequeue.lean:193-213`) differ from the Queue harness (`Props/Phase7/Queue.lean:150-170`): `recON` exists only in `DH`, `drainAgain` only in `QH`. `QueueFam3` and `QueueSegs` use `QH`; `QueueConcCore` is generic through `ChildI` but its rules and spec steps come from `Props/Phase7/Queue.lean`. Both sides of the twin run in `DH`. The 3–5 track estimate is a judgment; I did not verify it.
- `std.Dispatcher.futureHoldsResult`: "not reachable". Accurate: the statement quantifies over arbitrary user programs `ws`, n workers and every interleaving; the family chains follow fixed library code only. Decision 101 named this row as an example, and the track gave a reason not to take it. Accepted.
- No row moved in task 2; ids CE-0150..CE-0159 unused. Honest.

### N10 search rows

| Row | Outcome | Judgment |
|---|---|---|
| R1 `tryTakeN(Some(0))` | all 7 kinds throw `IllegalArgumentException` eagerly | "agree, not stated" justified: `QueueSource.tryTakeN` (`QueueSource.scala:61-63`) and `BaseBoundedAsyncQueue.tryTakeN` (`Q:700-701`) both call `assertMaxNPositive` first; no twin difference |
| R2 eager `finalizer(Outcome.canceled)` | probe confirms | "not filed" justified: N5 A4 class; no sentence promises a lazy call; the hypothesis `CanceledProg` of row 2 keeps it apart |
| R3 `SyncIO` throw vs raise | same cause as CE-0160 | added to the record: correct (section 2) |
| R4 `MonadCancel.Uncancelable#uncancelable = body(IdPoll)` (`K/MC:608-609`) | `SyncIO` runs the body at build time; a throw escapes `.attempt` | "not filed" justified: design since `8925a34577` (2020-12-26, "Added configurable root scope for MonadCancel"); `SyncIO` has no cancelation; a throwing or effectful `body` breaks the purity of the function; no sentence promises otherwise |
| R5 `MapRef` `access` twins | read only | covered by CE-0130 (track M, review 20): correct |

Duplicate searches of round 10 (5 queries, results listed): enough for section 6.

## 5. Review 34 conditions and CI (state at 2026-12-16, `gh run list`)

| Run | Workflow | Commit | State |
|---|---|---|---|
| `49773529502` | CI | `7e1ec65` | pending |
| `49763150194` | CI | `aaa754e` | cancelled |
| `49754761801` | CI | `95a3a5d` | cancelled |
| `49752443708` | CI | `dfeefc7` | in progress |
| `49726404850` | Paranoid kernel check (heavy proofs), sharded | `277680e` | in progress |
| `49726401622` | Paranoid kernel check | `277680e` | success |

- **Review 34 C1: not met yet.** The CI run on `dfeefc7` is still in progress; the runs on `95a3a5d` and `aaa754e` were cancelled by newer pushes. `7e1ec65` contains `dfeefc7`, so a green run on `7e1ec65` (or later) closes review 34 C1 and this batch's C1 together.
- **Review 34 C2: not met yet.** No paranoid run on a commit that contains `dfeefc7`.
- So the Q8, N8, Q9, N9, Q10 and N10 heavy modules are not yet built by CI. All proof verdicts of this batch depend on C1.

## 6. Gate judgment

**Batch 8.15: PASS on conditions C1, C2.** No blocker. Track Q10 closed review 34 N1 with a proven row that keeps every quantifier of `twinSeq` for the bounded and dropping pairs, by the bound-free half of the Q9 proof, and gave an honest ranking with reasons why no other open row is in reach. Track N10 closed review 34 N3 (variant 51, the `v3.6.4` one-lock `swap`, meets the conclusion on both refuting runs while variant 0 breaks it) and review 34 N5 (CE-0160, refuted on the unchanged variant-0 mirror, with witness, wrong function, fixed twin and a reproducer on five versions).

## Blockers

None.

## Conditions

- **C1** (batch 8.15 gate; replaces review 34 C1): CI green on `7e1ec65` (run `49773529502`) or on a later commit that contains it (a run cancelled by a newer push does not count): "Lean build and proof checks" (`Props/Phase7/Queue` with `twinSeqFinite`, `Props/Phase8/FinalizerThrowRaise`, `Proofs/Phase8/FinalizerThrowRaise` with its `decide +kernel` outcome sets), "Difftest runner (Scala)", inventory and wiki checks, and "Heavy proofs audit" with: `QueueTwinSeqFinite`; `HotswapSwapOwnFixed` with `HotswapSwapOwnFixedCommon`, `Std/HotswapFixedSwap` and `HotswapSwapOwnRuns/R_fix_ref`, `R_fix_clr`; the review 34 modules (`QueueTwinSeqOrdinary`; the changed `QueueConcCore`, `QueueConcChild`, `QueueConcSpec`, `QueueAsyncSpec`, `QueueProgPos`, `QueueProg`, `QueueTwinSeq`; `HotswapSwapOwn` with `HotswapSwapOwnCommon` and `R_own_ref`, `R_own_clr`, `R_own_w`, `R_own_v7`; `DequeueZeroFifoFixed`); and the review 33 modules (`DispatcherValue` with R01–R04, `DequeueZeroFifo`, `MultiFiberProg`). The printed axioms of `twinSeqFinite_proven`, `finalizerErrorKeepsPrimary_refuted`, `raise_sat`, `fix_ref_own`, `fix_clr_own`, `own_ref_not`, `own_clr_not` and of every theorem in review 34 C1 are a subset of `propext`, `Classical.choice`, `Quot.sound`. If a heavy module fails or the heavy job runs out of memory or time, the verdict of its row is HOLLOW (not settled) until fixed; do not drop a module from the audit to get green.
- **C2** (replaces review 34 C2): one `paranoid.yml` run and one sharded `paranoid-heavy.yml` run on a commit that contains `7e1ec65`; record each kernel × shard result in `raw/`. QUESTIONS.md Q7 (nanoda on the ACSeq shard, con-ron on `MapRefWitness`, leanchecker-paranoid on the `MutexSeqSpec` shard) **does not block this gate**: no batch 8.13–8.15 module is one of those declarations, and the user's default in Q7 keeps the jobs in the matrix. Conditions on that: (a) the red jobs are exactly those three known pairs, each recorded with its log line; (b) each new or changed batch 8.13–8.15 heavy module (list of C1) and `FinalizerThrowRaise` are checked green by all six kernels; if one of them is in a shard where a Q7 kernel fails before it reaches the module, rerun, or record that kernel result for the module as missing and keep this condition open. Any other red kernel job, or a kernel that rejects a constant, is a blocker.

## Notes

- N1 (low): the `IO#bracket` Scaladoc (`IO:305-326` at `v3.7.1`) is not cited by CE-0160 or the Props header. Its example supports the statement (use error raised, release error "reported on a side-channel"), but its first sentence (`IO:305-306`, "in case both the `release` function and the `use` function throws, the error raised by `release` gets signaled") read literally describes the throw behaviour of CE-0160. Add both to `promised_by`/`maybe_intended` (for and against), and note the internal contradiction of that Scaladoc block as a documentation point of the record.
- N2 (low): the entry lists `core.IO.bracketCase` in `rows`, but the statement only runs `guaranteeCaseIO`. Either add a `bracketCaseIO` case to the Lean refutation (the model already routes release through `guaranteeCaseIO`), or drop `core.IO.bracketCase` from `rows` and keep it in the record (the reproducer covers it). No inventory status depends on it (`core.IO.bracketCase` is already `modelled`).
- N3 (info): `CanceledProg` is not a documented precondition; it separates the N5 A4 class. It weakens the statement, so the refutation is stronger. If a later track proves the fixed twin for this row, drop or justify the hypothesis first.
- N4 (info): variant 51 is checked on two inputs and one schedule family. Enough for "evidence for the cause"; a proof of `hsSwapOwnV 51` would first need the review 34 N4 strengthening (allocating fiber, not resource index).
- N5 (info): the Q10 ranking says no open row is in reach of one track with the Q6–Q9 tools. Rank 1 (`std.Dequeue.queueTwin`/`seqSpec`) needs a core generic in the harness closures. The next proof batch should either fund that refactor as its own multi-track plan or pick a row outside the Queue tools (ranks 5–9 of the track P ranking).
- N6 (info): `wiki/log.md` entries of tracks Q10 and N10 keep one blank line between entries.
- N7: confidence 0.85. Facts come from reading code, diffs, `gh` output and the Scala source, not from a build. No CI run has finished on a commit that contains `0347a04`, so no green run has built the Q8–Q10 or N8–N10 heavy modules. Reproducer outputs, spike counts and probe tables are copied from the records, not verified.

## Metrics

- This batch: 2 new rows judged: 2 FAITHFUL (1 proven: `std.Queue.twinSeq.finite`; 1 refuted: `core.IO.guaranteeCase.finalizerErrorKeepsPrimary`). Re-checked: `std.Hotswap.swapReturnsOwn` (fixed twin added): FAITHFUL.
- Phase 8 (reviews 21–35): 40 distinct rows judged: 40 FAITHFUL (8 proven, 17 refuted, 15 open), 0 HOLLOW (review 34 count plus 2 new rows).
- Registry (all phases): 133 entries; 11 proven, 29 refuted, 93 open (recounted).
- Inventory: no row moved; 17 rows list a new entry (15 Queue, `core.IO.guaranteeCase`, `core.IO.bracketCase`).
- Bug records: CE-0160 new (CE-0150..CE-0159 and CE-0161..CE-0164 unused).
- Real library (copied): Q10 55212/55212 pairs (v3.7.1, series/3.x); CE-0160 deterministic on v3.7.1, series/3.x, series/3.7.x, 3.6.3, 3.5.7.
