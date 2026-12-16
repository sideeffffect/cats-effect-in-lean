# guarantee and bracket model, CE-0005 and CE-0160

> Sources: Cats Effect source at v3.7.1 (`IO.scala:338-371`, `:496-530`, `:967-972`, `:1826-1830`, `:2023-2064`; `kernel/.../MonadCancel.scala:344-456`; `laws/.../MonadCancelLaws.scala:28-29`); own Lean work and scala-cli runs, 2026-11-10
> Raw: [Review batch 36 notes](../../raw/project-decisions/2026-12-16-review-batch-36-notes.md); [Track N11 notes](../../raw/project-decisions/2026-12-16-phase8-track-n11-notes.md); [Review batch 35 notes](../../raw/project-decisions/2026-12-16-review-batch-35-notes.md); [Phase 8 track N10 notes](../../raw/project-decisions/2026-12-16-phase8-track-n10-notes.md); [Phase 8 track N8 notes](../../raw/project-decisions/2026-12-16-phase8-track-n8-notes.md); [Review batch 28 notes](../../raw/project-decisions/2026-12-15-review-batch-28-notes.md); [Review batch 6 notes](../../raw/project-decisions/2026-11-14-review-batch-6-notes.md); [Track G notes](../../raw/cats-effect/2026-11-10-track-g-bracket-notes.md); [Review 4 fix notes](../../raw/cats-effect/2026-11-10-track-g-review4-fix-notes.md); [Phase 8 track N notes](../../raw/project-decisions/2026-12-15-phase8-track-n-notes.md); [Phase 8 track N3 notes](../../raw/project-decisions/2026-12-15-phase8-track-n3-notes.md)

## Overview

Phase 6, track G. The model mirrors `IO#guarantee`, `IO#guaranteeCase`, `IO#bracket`, `IO#bracketCase`, `IO.bracketFull` and `reportError`, and the kernel defaults of `MonadCancel` with the `IO` operations as twins. The twin `IO.bracketFull` vs kernel `bracketFull` is refuted: CE-0005. Four other statements are `open` with smoke tests.

## Files

| File | Content |
|---|---|
| `Model/Bracket.lean` | Mirror (closures `BLam`, namespace 7), sources `Src`, builders, `LibEnv`, `isLib`, lemmas `libEnv_of_dispatch`, `call_congr`; fixed twin `fixedBracketFullIO` (not CE code) |
| `Model/BracketExamples.lean` | Small user environment for smoke tests |
| `Props/Phase6/Bracket.lean` | 5 properties; the harness `henv`/`HLam` of the invariants (counter cells, parent cancel) |
| `Proofs/Phase6/BracketWitness.lean` | Satisfiability witnesses of the 4 open entries (decision 53), kernel-checked, default build |
| `Proofs/Phase6/BracketFullTwin.lean` | `bracketFullIsKernelDefault_refuted` and the well-formed witness |
| `Proofs/Phase6/BracketFullFixed.lean` | Fixed-twin check (decision 39); in `lean_lib TwinChecks` (several minutes), built by `scripts/check_twin_checks.sh` |
| `Proofs/Phase6/BracketSmoke.lean` | In `TwinChecks` (about 6 min). Kernel-checked smoke tests: the law (14 pairs + wrong-function test), the pure-use twin (4) |
| `test/Phase6/BracketSmokeParent.lean` | `#guard` smoke tests of the two invariants (parent cancel, about 3,000 states per program; `decide +kernel` needs about 19 GB, so not in the build). Run: `lake env lean test/Phase6/BracketSmokeParent.lean` |

## Mirror rules

- `F = IO`. Each Scala lambda is a library closure (odd id). A captured `IO` is a source code: `Src.ext s` is the caller's program (`ioOf s`); other `Src` cases are terms the mirror builds.
- A user function (`finalizer`, `acquire`, `use`, `release`) is called inside the lambda body, as in Scala: `finalizer(Outcome.canceled)` runs when the `guaranteeCase` body runs. Effects come first; a throw of the user function is a throw of the lambda.
- Leaf lambdas (`_ => this`, `_ => fin`, `(a, _) => release(a)`, `release(a, _)`) run inline. So the mirror calls user code only on even ids, and an environment without recursion is a `LibEnv` (`libEnv_of_dispatch`).
- `ec.reportFailure(t)` is the user effect `UserEffect.report` (new). It logs `TraceEv.reportFailure`, which `Obs.reports` observes.
- `IO.defer(t)` = `Delay(thunk).flatMap(ev)`: the thunk returns `unit` and `ev` does the work. Same iteration, same `try` (`IOFiber.scala:420-437`).

## Twins

| Pair | Result |
|---|---|
| `IO#guarantee` vs kernel `guarantee` (= `IO#guaranteeCase(_ => fin)`) | the law `guaranteeIsGuaranteeCase`; open, smoke tests agree |
| `IO#guaranteeCase` vs kernel `guaranteeCase` | differ only in `reports`: the kernel drops a finalizer error in the error case, IO reports it. Deliberate; not registered |
| finalizer function that throws vs one that raises, for `Errored(E1)` (track N8, review 32 N4) | **candidate, not filed**. `IO#guaranteeCase` (`IO.scala:527`) and `bracketCase`: a throw of `finalizer(...)` leaves the handler before `.reportError` exists, so the result is `Left(E2)` and nothing is reported; a raised E2 gives `Left(E1)` and reports E2. The kernel default: throw `Left(E2)`, raise `Left(E1)` (swallowed). `IO#onError(pf)` has no `reportError` and gives `Left(E2)` for both. The `reportError` commits (`40a7dde791`, `4764d05e48`) keep the primary error, so the throw case goes against their intent. Low; a Lean refutation needs a fixed-twin variant in `Model/Bracket.lean` |
| `IO.bracketFull` vs kernel `bracketFull` | refuted (CE-0005) |
| `IO#bracket`/`bracketCase` vs kernel | the kernel calls the virtual `bracketFull` = `IO.bracketFull`: same closures |

## CE-0005

`IO.bracketFull` builds `IO.defer(poll(use(a)))`: `use(a)` is called while the fiber is masked. The kernel builds `poll(unit >> use(a))`: unmask first. With a cancel request during acquire (parent cancel, or `IO.canceled` in acquire) and a `use` that throws, IO ends `Errored(e)` and release gets `Errored(e)`; the kernel ends `Canceled` and release gets `Canceled`. An effectful `use` runs only in IO. The model predicted this before the Scala run. Reproduced on 3.7.1, series/3.x, series/3.7.x. Priority low. Fix: `poll(IO.defer(use(a)))`.

## CE-0160

Track N10 (Phase 8 batch 8.15; review batch 34 N5). `IO#guaranteeCase` calls `finalizer(Outcome.errored(e))` in the `onError` handler before `.reportError` exists (`IO.scala:527`). A finalizer function that throws `E2` replaces the source error `E1`, and `E2` is not reported. A finalizer that returns `IO.raiseError(E2)` keeps `E1` and reports `E2`. `IO` otherwise treats a throw in a user function like a raise (`IOSuite.scala:264-283`).

- Statement `core.IO.guaranteeCase.finalizerErrorKeepsPrimary` (`Props/Phase8/FinalizerThrowRaise.lean`): source `IO.raiseError(e1)`, finalizer fails with `t` in either form (`FailsWith`), every schedule: outcome `Errored(e1)` and `t` reported.
- Refuted (`Proofs/Phase8/FinalizerThrowRaise.lean`): exact sets, throw form `{Errored(E2), no report}`; witness raise form `{Errored(E1), [E2]}`; wrong function kernel default `{Errored(E1), []}`; fixed twin `IO.defer(finalizer(...)).reportError` (wrapper environment, namespace 166) `{Errored(E1), [E2]}` for both forms.
- `Model/Bracket.lean` is unchanged: variant 0 already mirrors the eager call. No heavy module was rebuilt.
- Real library: `reproducers/CE-0160` REPRODUCED on 3.7.1, series/3.x, series/3.7.x, 3.6.3, 3.5.7. `SyncIO` (kernel default) has the same throw-vs-raise asymmetry without a report (probe K/K2). Priority low. Record: `bugs/CE-0160.yaml`.
- Not filed (track N5 A4 class): `finalizer(Outcome.canceled)` is called on every run, also without a cancel (`IO.scala:525`); a finalizer that throws for `Canceled` fails a successful source (track N10 probe R2).
- Review batch 35 ([review](../../review/2026-12-16-review-batch-35.md)): FAITHFUL (refuted). The `IO#bracket` Scaladoc (`IO.scala:305-326` at v3.7.1) contradicts itself: its example says the use error is raised and the release error "reported on a side-channel" (supports CE-0160), but its first sentence (`:305-306`) says "the error raised by `release` gets signaled" when both "throw". CE-0160 should cite both (N1). The entry lists `core.IO.bracketCase`, but the Lean statement runs only `guaranteeCaseIO` (N2).
- Track N11 (review 35 N2): the statement is now `guaranteeCaseKeepsPrimary ∧ bracketCaseKeepsPrimary`. The second part runs `bracketCaseIO` (`IO.scala:370-371`, `bracketFull` `:1826-1830`: the finalizer is `release(a, _)`) on `IO.pure(a)` with `use(a) = IO.raiseError(e1)` and a release that throws or raises `t` for `(a, Errored(e1))` (the `IO#bracket` Scaladoc example). Exact sets: throw `{Errored(E2), no report}` (`bc_throw_outcomes`), raise `{Errored(E1), [E2]}` (`bc_raise_sat`), fixed twin both `{Errored(E1), [E2]}`. Each part is refuted on its own. `WellFormed` of `bracketCaseIO` as a root is never true, so the part uses `WellFormed` of the source and `UserFnOK use`, `UserFnOK rel`.
- Track N11 probe T1 said that `Resource.make`/`makeCase`/`onFinalizeCase` release functions have the same asymmetry (`Resource.fold` uses `F.bracketFull`). This was correct only for `makeCase`/`onFinalizeCase` with an `Errored`-only throw (see the correction below).
- Correction (review batch 36 N1): only `makeCase` (or `onFinalizeCase`) with a release that throws for `Errored` only goes through `IO.scala:527` (probe T4a). `Resource.make(acquire)(release)` = `apply(acquire.map(a => a -> release(a)))` (`Resource.scala:900-902`, `:826-831`) calls `release(a)` when the acquire finishes: a throwing `make` release fails the acquire, `use` never runs, and the acquired resource has no release (reproducer case E shows this, not CE-0160). An always-throwing `onFinalizeCase` function throws on the eager `Outcome.canceled` call (`IO.scala:525`). Both are the N5 A4 class (a user function that throws when the program is built), not filed.
- Review batch 36 ([review](../../review/2026-12-16-review-batch-36.md)): FAITHFUL (refuted) with the `bracketCase` part; review 35 N2 closed.
- Track N12 ([notes](../../raw/project-decisions/2026-12-16-phase8-track-n12-notes.md)): probe T4a (`makeCase`, release throws E2 for `Errored` only) gives `Left(E2)`, nothing reported, `use` ran; the raise twin gives `Left(E1)`, `E2` reported. Reproducer cases E and F now use `makeCase` (v3.7.1 and series/3.x: `REPRODUCED CE-0160`). The registered `finalizerErrorKeepsPrimary_refuted` now uses both part refutations in its term, so the registry audit checks the axioms of both (review 36 N4).

## Properties

| Entry | Status | Note |
|---|---|---|
| `core.IO.bracketFull.kernelDefaultTwin` | refuted | witness: acquire `IO.canceled`, use throws |
| `core.IO.bracketFull.kernelDefaultTwin.pureUse` | open | ordinary inputs; needs a simulation proof |
| `laws.MonadCancelLaws.guaranteeIsGuaranteeCase.IO` | open | 14 smoke pairs, wrong-function test |
| `core.IO.bracket.releaseOnce` | open | parent cancels child (decision 50); harness counters: cell 0 acquire done, cell 1 release started; claim cell 1 = cell 0 |
| `core.IO.guaranteeCase.unitBracketCase` | open | Phase 8 track N; Scaladoc `IO.scala:516-518` (section below) |
| `core.IO.guarantee.finalizerOnce` | open | same harness; cell 0 `fa` started, cell 1 finalizer started; claim cell 1 ≤ 1 and cell 0 ≤ cell 1 |

### Review batch 4: restated invariants (decisions 53, 54)

The first form of the two invariants was vacuous. Its hypothesis `MarkersOnly` ("no user code other than the markers emits `A`/`R`, and no user program names a marker") never held together with the others: `release` had to name the marker, and a library closure (`BLam.thenUse m a`, good for any even `m`) forwarded a marker emit. A naive fix (check only even ids) would make the guarantee statement false for a correct `guarantee`, because user code could re-run an unprotected marker.

The new form: the test program is a harness (`henv`, closures `HLam`, namespace 40), not a hypothesis on an arbitrary environment. It first makes two counter cells; the markers are harness closures that capture the cell handle. `WellFormed` with no handle at the start makes the cells unreachable for user code: it cannot write them, name a marker, or forward one (a good `BLam` takes only user functions or `Bracket` leaves as function fields). The quantifiers stay the same: all user code `u`, all `WellFormed` acquire programs `a0`, all user `use`/`rel` (`k`/`q`), all schedules. So this fixes the statement; it does not weaken it.

- Satisfiability witnesses (kernel-checked, `BracketWitness.lean`): for each entry one input that meets all hypotheses and reaches the interesting case. The invariants: acquire done (or `fa` started), release run once, child canceled by the parent. `pureUse`: acquire `IO.canceled`, pure `use`, left side `Canceled`. The law: `fa` raises, `fin` emits, left side runs `fin`.
- Smoke (`test/Phase6/BracketSmokeParent.lean`, `#guard`, hypotheses checked too): bracket, 4 acquires x 4 uses plus 2 releases that suspend or cancel themselves; guarantee, 4 x 3. The claim holds for every observation of the exact outcome sets. Wrong-function test: a bracket without release (`childOf` `g = 2`) and a guarantee without finalizer (`g = 3`) break the claims.

**Review batch 6 (2026-11-14): still HOLLOW.** User code can forward the counter source through a `Bracket` leaf stored as a number: `BLam.thenUse (BLam.constThis (Src.ext (srcAcq 0)).toVal).id ()` holds no top-level handle, is `good`, and runs `a0.flatMap(markA 0)` again. `WF.captured` does not decode closure ids in fields. Fix: a deep `captured`, or a deep scan for the counter handles without an escape clause. See [review batch 6](../../review/2026-11-14-review-batch-6.md). **Fixed (decision 56, 2026-11-14):** `WellFormed` takes a `Lib` with function fields (`Bracket.lib`), and `WF.captured` follows them, so the leaf forgery is rejected (regression `example`s in `Proofs/Phase6/PrivacyExamples.lean`). The statements use `WellFormed lib`. **Decision 58 (2026-11-15):** function fields and the `Src.ext` data that `hioOf` runs (`srcFa`, `srcFin`) are `Val.fn` references; review batch 8 F1 is a regression example.

Why open: a proof for all programs needs a simulation or a state invariant over `Sched.tickP` and all of `Step.lean`. Not done.

Earlier caveat (track Res, 2026-11-10): `MarkersOnly` also restricted odd (library) ids, so the old invariants could be vacuous. Review batch 4 confirmed it. Resolved by the harness restatement above (no `MarkersOnly` any more) The shared harness-privacy module is now `Props/Phase6/HarnessPrivacy.lean` (decision 56).

### Phase 8 track N: `guaranteeCase` as `IO.unit.bracketCase` (2026-12-15)

`IO.scala:516-518` says `io.guaranteeCase(f) <-> IO.unit.bracketCase(_ => io)((_, e) => f(e))`, "This equivalence always holds". Statement `Props/Phase8/GuaranteeCaseBracket.lean`: every `LibEnv`, `io`, `f`; `use` is `_ => io` (`constProg`), `rel` calls `f` on the outcome (`RelIsSnd`); `WellFormed` of `io` and of the left side; `use`, `rel` user closures with available captures (`UserFnOK`). Conclusion `IOEqv` (exact outcome sets). The first form had `WellFormed` of the right side: never true, because the right side names the library closure `_ => this` (decision 58). The satisfiability witness found it (`Proofs/Phase8/GuaranteeCaseBracketWitness.lean`); a `rel` that drops `f` breaks the conclusion. Open: needs a simulation proof (the two sides have different step counts). Smoke: [Phase 8 search](../methodology/phase8-search.md#batch-86-track-n-new-candidates-in-modelled-areas-2026-12-15).

### Phase 8 track N3: `guarantee` as `IO.unit.bracket` (2026-12-15)

`IO.scala:490` says `io.guarantee(f) <-> IO.unit.bracket(_ => io)(_ => f)`, "This equivalence always holds" (candidate G1, twin of the track N row). Statement `Props/Phase8/GuaranteeBracket.lean` (`core.IO.guarantee.unitBracket`): every `LibEnv`, `io = ioOf s`, `f = ioOf fs` (an `IO` value); `use = _ => io`, `rel = _ => f` (`constProg`); `WellFormed` of `io`, `f` and the left side; `UserFnOK use`, `UserFnOK rel`; conclusion `IOEqv` of `guaranteeIO` and `bracketIO` (`bracketCase` with `dropOc`, then `IO.bracketFull`). Witness `guaranteeIsUnitBracket_satisfiable` (both exact sets `{Errored(E2), out [3]}`); wrong functions `wrongRel_differs` (`rel = _ => IO.unit`) and `wrongGuarantee_differs` (a `guarantee` without `f`). Open (needs a simulation proof, as the track N row). Smoke counts: [track N3 notes](../../raw/project-decisions/2026-12-15-phase8-track-n3-notes.md).


Review batch 28 ([review](../../review/2026-12-15-review-batch-28.md)): `core.IO.guarantee.unitBracket` FAITHFUL (statement; open). `WellFormed f` is the decision 27 type invariant (no forged handles; with `H0 = []` the same restriction as for `io`); it does not exclude a finalizer that raises, cancels, suspends or never returns. Wrong functions input-level (kernel), as for the twin. Limit as the twin: no outside cancel in `EqvP`.
## Difftest (format v2)

Ops `guarantee`, `bracket`, `bracketCase`, `bracketFull` ([format](../methodology/difftest-program-format.md)). Agreement: per op 51,290 to 55,575 agreeing cases over seeds 1-3 (details in the raw note). The language cannot make a throwing `use`, so CE-0005 is only in the reproducer.

After the merge with tracks R and D (one format v2 with `race`, `raceOutcome`, `both`, `bothOutcome`; D's `runtime` thresholds): `difftest/py/opcount.py --seeds 11 12 13 --n 20000` with all 8 v2 ops: 60,000 cases, all agree. Cases per op: race 3,908, raceOutcome 3,384, both 3,973, bothOutcome 3,475, guarantee 4,152, bracket 3,678, bracketCase 3,687, bracketFull 3,925. The generator weights of the track G ops were lowered (guarantee 1.0, bracket* 0.8, tpl_bracket 1.0), so the v1 and track R coverage minimums of `selftest.py` still hold.

## See Also

- [Kernel typeclasses model](kernel-typeclasses-model.md)
- [Resource model and CE-0002](resource-model.md)
- [Phase 8 search](../methodology/phase8-search.md) (track N10: CE-0160)
- [Resource use, allocated, both, and CE-0020](resource-use-both-model.md)
- [Outcome sets, Eqv and the IO laws](../semantics/outcome-equivalence.md)
- [Difftest program format](../methodology/difftest-program-format.md)
- [Bug history](bug-history.md)
