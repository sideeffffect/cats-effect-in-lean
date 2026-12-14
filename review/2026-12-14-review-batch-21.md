# Review batch 21 (2026-12-14): Phase 8 batch 8.1 gate (tracks F and E)

Reviewer: independent agent. It did not write the code. It read the Lean source (mirrors, Props, registry entries, refutations, fixed twins, certificate module, smoke tools), the bug records and reproducers, the inventory diff, the raw notes, the wiki and the Scala source at `v3.7.1` (`~/Projects/cats-effect`, read only, HEAD `eb0cc258` not changed). It did not run a build, Lean, a test, sbt, a smoke tool or a difftest. It ran only read-only commands: `gh run list` on this repository; `gh issue view 681`, `2962`, `3151` and `gh api` (issue 681 comments) on `typelevel/cats-effect`; `gh api` (file contents of `core/shared/src/main/scala/fs2/Stream.scala`) on `typelevel/fs2`; `gh search code tryTakeN --owner typelevel`; `git log -S`/`git show` in the Cats Effect checkout; `python3 scripts/check_wiki.py`; `python3 scripts/check_forbidden.py`.
Reviewed commit: `e37a72d` (`origin/main`). Range: `77a1602..e37a72d` (track F: `e918f97`, `c43dd6a`, `703b29c`, `a7ca113`, `6a29cee`, merged in `b4e0a71`; track E: `7f49e0c` to `e37a72d`).
Rubric: `AGENTS.md` section 5 (MIRROR, PROPERTY, SETTLED, wrong-function test; when unsure, the answer is no); decisions 39, 54, 63, 69, 72, 73; review batch 20.
Abbreviations: `FIB` = `core/shared/src/main/scala/cats/effect/IOFiber.scala`, `MC` = `kernel/shared/src/main/scala/cats/effect/kernel/MonadCancel.scala`, `Q` = `std/shared/src/main/scala/cats/effect/std/Queue.scala`, `QS` = `.../std/QueueSource.scala`, `K/Ref` = `kernel/shared/src/main/scala/cats/effect/kernel/Ref.scala`, all at `v3.7.1`.

## Summary

| # | Entry | Status | MIRROR | PROPERTY | SETTLED | Wrong function / fixed twin (file, declaration) | Verdict |
|---|---|---|---|---|---|---|---|
| 1 | `std.Dequeue.noLoss` | refuted (CE-0121) | yes | yes | yes | fixed twin variant 70 (`DequeueTakeNFixed.fixed_takeN_dq`, `old_takeN_fails_dq`) | FAITHFUL |
| 2 | `std.PQueue.noLoss` | refuted (CE-0121) | yes | yes | yes | fixed twin variant 70 (`fixed_takeN_pq`, `old_takeN_fails_pq`) | FAITHFUL |
| 3 | `std.Queue.noLossTakeN` (new) | refuted (CE-0121) | yes | yes | yes | real twin `BaseBoundedAsyncQueue#tryTakeN` in the same domain; Lean fixed twin of the `Queue` loop: by reading only (N2) | FAITHFUL |
| 4 | `std.Dequeue.queueTwin` (`DqQueueTwinV`) | open | yes | yes | open | `DequeueTwin.twin_oneSided : ¬ DqQueueTwinV twinV` (certificate, 1,085 states) | FAITHFUL (statement) |
| 5 | `std.MapRef.access.keyIndependent` | refuted (CE-0130, kind `doc`) | yes | yes (doc text + twins) | yes | `chm_meets`, `sharded2_meets` (unchanged) | FAITHFUL; CE-0130 is a doc gap, not a library bug |
| 6 | `core.IO.guarantee.finalizerOnce` | refuted (CE-0140) | yes | yes | yes | fixed twin `specMaskModel` (`PollInFinalizerFixed.fixed_guarantee`, `v371_guarantee`) | FAITHFUL |
| 7 | `core.IO.bracket.releaseOnce` | refuted (CE-0140) | yes | yes | yes | fixed twin `specMaskModel` (`fixed_bracket`, `v371_bracket`) | FAITHFUL |
| 8 | `core.IO.guarantee.finalizerOnce.noPoll` (new) | open | yes | yes (companion, narrower class, E2) | open | harness variants `g = 3` (no finalizer) in `bracketsmoke`; by reading "never run / run twice" break it | FAITHFUL (statement) |
| 9 | `core.IO.bracket.releaseOnce.noPoll` (new) | open | yes | yes (companion, narrower class, E2) | open | harness variant `g = 2` (no release) in `bracketsmoke` | FAITHFUL (statement) |
| 10 | `core.IO.racePair.loserReported` (new, heavy) | refuted (CE-0141) | yes | yes (twin, source (a)) | yes | fixed twin: by reading only (E1, C3) | FAITHFUL |

Proven / refuted / open: 0 / 7 / 3. Counted (FAITHFUL): 0 / 7 / 3. HOLLOW: 0.
Batch 20 conditions C2–C6 (track F): all closed (section 1).
Candidate (b) (masked-end `Succeeded`): deliberate; the decision is correct (section 6).
Search table: honest in its numbers; four claims of the article were not exact; I corrected them in the wiki (section 7).
Blockers: none. Gate batch 8.1: **PASS, on condition C1** (CI). C2–C5 before the Phase 8 gate.

---

## 1. Track F: batch 20 conditions C2–C6

| Condition | Asked | Found | Closed |
|---|---|---|---|
| C2 (a) | `maybe_intended` "possible" with three facts | `bugs/CE-0121.yaml` `maybe_intended`: "Possible", facts (1) `Monad`-only signature (`QS:53`), (2) Scaladoc "simply recursively calling tryTake" (`QS:42-45`, checked), (3) a whole non-blocking call can be masked; the #2920 rule for the other side | yes |
| C2 (b) | `likelihood` rewritten, priority low or evidence of a common caller | `priority: low`; `likelihood` names the three caller groups and fs2 `Stream.fromQueueUnterminated` (no mask) | yes |
| C2 (c) | Lean fixed twin and a `TwinChecks` module | Variant `vFixedTakeN = 70` in `Std/Dequeue.lean` and `Std/PQueue.lean`: `opIO` runs `.uncancelable (fixedTakeNBody …).fn` for `tryTakeN`; the body is the unchanged `tryTakeNIO` loop. `70` is above every `vcode` (largest op index 13, so `vcode 13 3 = 56`; no clash). `Proofs/Phase7/DequeueTakeNFixed.lean`: refuting input, 11 schedules (`[]`, `takeNCs`, 9 two-preemption schedules), variant 70 meets `noLoss` for `Dequeue` and `PQueue`, variant 0 fails; `all_checks` in `scripts/check_twin_checks.sh` and in lean_lib `TwinChecks`. | yes |
| C3 | `DqQueueTwinV v`, kernel refutation of a one-sided variant, companion named | `Props/Phase7/Dequeue.lean`: `SameResultsV v`, `DqQueueTwinV v`, `dqQueueTwin = DqQueueTwinV 0`; the variant applies to the dequeue side only (`newIO` ignores it for a track Q queue). `Proofs/Phase7/DequeueTwin.lean`: `twinV = vcode 2 2` (`tryOfferBack` drops), script `[tryOffer 1]`, `cap = 1`, `join [0]`; queue side one kernel run; dequeue side `cert_exact` (5 chunks of 220, `succ_length ≤ 1100`), `twin_check` (no dequeue observation equals the queue observation, and one `Succeeded(())` exists, so not vacuous), `twin_oneSided` via `outcomesP_iff_of_cert`. Module in `heavyModules` and lean_lib `HeavyProofs`. Registry note names `dqSeqSpec`. | yes |
| C4 | CE-0130 as doc gap, `semantics.md`, `MR:27` | `kind: doc`, title "doc gap, deliberate behaviour", status "NOT a library bug", `MapRef.scala:27` in the record and the registry note; `semantics.md` line with PR #2901, `5d95d65ffa`, PR #4116 | yes |
| C5 | MapRef Invariant rows `todo` | `std.MapRef.mapRefInvariant`, `std.MapRef.MapRefInvariant.imap`: `todo`, no exclusion | yes |
| C6 | `tryTakeN` in the track Q model and a `noLoss` with it | `Std/QueueFactory.lean` (namespace 56, `takeNLoopIO`, `tryTakeNIO`), `QueueAsync.bTryTakeNIO`; statement 14 `qNoLossTakeN`; entry `std.Queue.noLossTakeN` refuted; difftest op `qTryTakeN` 63,000 of 63,000; the two track Q `noLoss` notes say they have no `tryTakeN` | yes |

## 2. Track F mirror: `tryTakeN` of the `Queue` family

- `QueueFactory.tryTakeNIO` dispatch: `AbstractQueue` (`BoundedQueue`, `DroppingQueue`, `CircularBufferQueue`), `Synchronous` and `UnboundedAsyncQueue` use the default loop; `BaseBoundedAsyncQueue` uses its override. Checked: `Q:871-873` `UnboundedAsyncQueue` has no `tryTakeN`; `Q:700` `override def tryTakeN` in `BaseBoundedAsyncQueue`; `Q:74-90` `bounded` picks the `Async` queue only for `1 < capacity < 65534`.
- `takeNLoopIO` mirrors `QS:65-72` (`i ≥ limit` → `pure(acc.reverse)`; else `tryTake flatMap {Some → loop(i + 1); None → pure(acc.reverse)}`), `None` → `Int.MaxValue` (`QS:74-76`). Correct.
- `QA.bTryTakeN` mirrors `Q:703-735`: one `delay`; `buffer.drain(limit)` from the front; then `loop(back.length)`. `notifyUpTo` mirrors the `@tailrec loop(i)`: stop when `i < 0` (`k = 0`), stop on an empty list (`FailureSignal`), a `null` cell loops with the same `i`, a live cell is called and loops with `i - 1`. So up to `back.length + 1` offerers are woken, as the code does (the comment at `Q:732` says "up to back.length"; the mirror follows the code). Correct.
- `QTakeNKind` uses the kinds of track Q's `ConcKeep` and `AsyncKeep` (queues that never drop). `QTakeNOp` = the `Queue` methods plus `tryTakeN`. The refutation (`qNoLossTakeN_refuted`, `Queue.unbounded`, schedule `takeNCsQ`) is the track D pattern. SETTLED yes.

MIRROR: yes for entries 1–4.

## 3. Track F flags

**F1: CE-0121 also affects `Queue.bounded`.** True: `bounded(1)`, `bounded(n ≥ 65534)` and `bounded` for a non-`Async` `F` give `BoundedQueue` (`AbstractQueue`, default loop), and `bounded(0)` gives `Synchronous` (default loop). The record says so in `summary` and `functions`, and the reproducer prints `Queue.bounded(70000)` 20/20 (v3.7.1 and `series/3.x`). The verdict line does not use it, and the title names only `Dequeue`, `PQueue`, `Queue.unbounded`. This is not dishonest: the extra case cannot turn `NOT REPRODUCED` into `REPRODUCED`. N1: add "Queue.bounded outside 2..65533" to the title. Not a condition.

**F2: kind `doc` vs `doc-mismatch`.** Not an inconsistency. `doc-mismatch` (CE-0002, CE-0060) means the code breaks a documented promise and counts as a bug. `doc` (CE-0130) means deliberate behaviour with a Scaladoc gap; it does not count as a library bug. Batch 20 C4 asked for `doc`. The two kinds mean different things. The kinds were not written down anywhere; I added the two meanings to `wiki/methodology/agent-workflow.md` (review log line).

**F3: the fs2 claim.** I checked it with read-only `gh api` (2026-12-14): `fs2/core/shared/src/main/scala/fs2/Stream.scala:3745-3746` at `main`: `f0.flatMap(queue.tryTakeN(someLimit)(f0)) { case Nil => f0.map2(queue.take, queue.tryTakeN(someLimitLess1)(f0))(_ :: _) … }`, with `F: Functor`/`Monad` only, no mask. The claim is correct. New evidence for `likelihood`: Cats Effect's own caller, `Dispatcher` (`std/.../Dispatcher.scala:567`, `tasks.tryTakeN(None)` on a `Queue.unbounded`, `:519`), runs inside `taskR flatModify`, and `Ref#flatModify` is `F.uncancelable(_ => F.flatten(modify(f)))` (`K/Ref:123-124`). So the library masks the whole call and loses nothing. This supports priority low. N5: add this to the record.

## 4. Track E: CE-0140 (`guarantee.finalizerOnce`, `bracket.releaseOnce`)

**Mechanism (checked line by line at v3.7.1).** `FIB:562-563` `masks += 1; val id = masks`; `FIB:593-594` `if (masks == cur.id && (self eq cur.self)) masks -= 1`; `FIB:532-536` `Canceled` finalizes when unmasked; `FIB:1132-1163` `prepareFiberForCancelation`: `masks += 1` only when `!finalizing` (`:1145`), then `finalizers.pop()`; with no finalizer left, `cb` (null the second time), `done(Canceled)`, `EndFiber`; `FIB:242-244` the run loop checks `shouldFinalize()` before every step; `FIB:1172-1176` `shouldFinalize = canceled && masks == 0`. The trace: region id 1, `poll(canceled)` → masks 0 → finalize, masks 1 → the inner finalizer `poll(unit)` matches id 1 → masks 0 → next step: `prepareFiberForCancelation(null)` pops the guarantee finalizer, and the next step drops it before it runs. The record is correct. `git log -S` on the two lines: they date from `3fdc5ce00c` (2020-07-04, "Swapped masking to a more efficient representation"); no later deliberate change.

**Refutation.** `Proofs/Phase8/PollInFinalizer.lean`: user code `k = 2` → `uncancelable(f4)`, `f4 = poll => poll(canceled).onCancel(poll(unit))`, `q = 6` → `unit`. `wf` proves `WellFormed` (incl. `PollOpaque`) for this user code, so no hypothesis assumes the bug away. `finRun`, `relRun` (kernel): root `Succeeded(Canceled)`, mark 0 once, mark 1 zero times. Theorem types are exactly `¬ guaranteeFinalizerOnce`, `¬ bracketReleaseOnce`. SETTLED yes.

**Fixed twin (decision 39).** `PollInFinalizerFixed.lean`: the same mirror with `specMaskModel` (fresh ids; `finalizeMask` pushes reserved id 0 that no `poll` holds) meets both claims on 63 schedules per input; the v3.7.1 mirror breaks both. All schedules: `test/Phase8/PollInFinalizerTwin.lean` (compiled `#guard`). In `TwinChecks`. N4: `specMaskModel` changes every mask id, not only the finalizer mask; it is option (b) of `possible_fix`, not option (a). Acceptable.

**Record.** All required fields. `promised_by`: `MC:259-262` ("Polling in the wrong order" is a no-op; checked), issue #681 quote (checked with `gh api`: SystemFw, 2019-10-25, "I'd say that that's a no-op and things inside onCancel are uninterruptible"). `priority: medium`, `likelihood` "low to medium", `maybe_intended: Unlikely`: honest. The trigger is legal and deterministic; the effect is a silent leak and a hang. Duplicates: 20 queries recorded.

N3: effect (2) (outside `cancel` never returns) is shown only by reproducer (C). The Lean run is a self-cancel inside the child (root `Succeeded`), so no Lean statement covers "cancel returns". Consider an open property for it.

Verdict entries 6 and 7: **FAITHFUL.** Rows: `kernel.MonadCancel.bracket` went back to `todo` because the witness does not run it. Correct.

## 5. Track E: the `*.noPoll` entries (flag E2)

- Statement: the old claims plus `UserNoPoll u` (no program that user code returns contains `unmaskRunLoop`) and, for `bracket`, `hasUnmask a0 = false`. `hasUnmask` covers every `IO` constructor with an `IO` child (`map`, `flatMap`, `attempt`, `handleErrorWith`, `start`, `evalOn`, `onCancel`, `racePair`, `unmaskRunLoop`; checked against `Model/Syntax.lean`). Closures are covered by `UserNoPoll` itself. The library mirror's own `poll`s stay.
- **E2 judgement.** `UserNoPoll` forbids every applied `poll` in user code, also in a body (`uncancelable(poll => poll(fa).onCancel(fin))`, the most common masked pattern). So the class is much smaller than "no `poll` inside a finalizer". It is still acceptable as the ordinary-input companion that `AGENTS.md` asks for: it does not replace the refuted statement, both notes name CE-0140, and the Props doc comment says the class is smaller and why (a syntactic test on finalizers cannot see a `poll` that a user function applies later). It is not a documented precondition; it is a stated input class, as `noLossNoTakeN` in batch 20. But "it holds for most user code" (Props doc comment) is too strong for code that uses `uncancelable`. C5 asks for evidence on the middle class (poll in a body only).
- Wrong function: the harness has `g = 2` (no release) and `g = 3` (no finalizer); `bracketsmoke` counts 1,727 breaks. By reading, "run the finalizer twice" breaks `count o 1 ≤ 1`, "never" breaks `count o 0 ≤ count o 1`. There is no kernel `_wrong` theorem for these two entries; the Phase 6 witnesses (`BracketWitness`) cover the same harness. Acceptable for open statements.

Verdict entries 8 and 9: **FAITHFUL (statement)**, with C5.

## 6. Track E: candidate (b), masked-end `Succeeded`

- `IOSuite.scala:1307-1312` asserts `Outcome.succeeded(IO.unit)` for `IO.uncancelable(_ => IO.canceled.onCancel(IO.unit)).start.flatMap(_.join)`; `:1192-1195` asserts self-cancel with a following `flatMap`. Both checked. A behaviour that the library's own test suite asserts is deliberate. The `semantics.md` entry is correct.
- PureConc (`kernel-testkit/.../pure.scala:199-206`): a masked `canceled` is `ctx.self.cancel` (first-wins `tryPut`), so the fiber ends `Canceled`. The divergence is real, but PureConc is the test model; the `IO` behaviour is the asserted one.
- `test/Phase8/MaskedEndSucceeded.lean`: three `#guard`s on exact sets (counter and spec masks agree; with `flatMap` → `Canceled`). N7: the file checks the root program, IOSuite checks a started fiber; the run loop is the same for both. A `start`/`join` variant would match the test exactly. Not needed.

Decision: **correct.**

## 7. Track E: CE-0141 (`racePair.loserReported`, flags E1 and E5)

- Mechanism checked: `FIB:1099-1103` `if (!callbacks(oc) && runtime.config.reportUnhandledFiberErrors)` reports `Errored`; `FIB:934-935` both race fibers get a callback; `start` (`FIB:890-906`) gives none. `git log -S "callbacks(oc)"`: the report comes from `1b503eeda7` (2022-03-03, "Implemented unhandled error reporting for orphan fibers").
- Statement: for every `WellFormedIO` user code, `fb`, and `w` that ignores the handle, an error that `start(fb) >> w` can report, `racePair(IO.unit, fb) >> w` can report too. Twin, source (a). The hypotheses are type and harness invariants only. The "can report" form is weak but enough: the refutation shows "never" on the race side.
- Refutation: `startRun` (one kernel run reports `E7`), `raceSet` (exact outcome set, fuel 20000, all `PChoice` schedules: no report at all), `outcomesPList_sound` connects the list to `outcomesP`. Theorem type `¬ racePairLoserReported`. Heavy module (158 s, 13.7 GB) in `heavyModules`. SETTLED yes.
- **E1 (fixed twin).** Decision 39 is not met formally: the twin is argued, not checked. By reading, with the fix (the race callback answers "not handled" once the race is decided), the loser's `done` takes the report branch in the schedules where `IO.unit` wins, so the fixed twin meets the statement. Precedents: CE-0003 (batch 3) and CE-0121 (batch 20) passed the gate on reading, with a condition. Same here: C3.
- **E5 (priority and `maybe_intended`).** Priority low is honest: only lost diagnostics, and only for callers that drop the loser. `maybe_intended: Possible` is honest but two facts are wrong or missing (C2): (1) issue #3151 is **closed** (2022-09-24, title "Allow configuration of unhandled fiber error messages"), not "open … Make unhandled fiber errors reporting configurable"; the `reportUnhandledFiberErrors` flag (commit `d4945c6a71`) came from it. (2) The feature commit is titled "orphan fibers": a fiber with no listener. A race loser has a listener (the race callback), so the authors may not have meant to report it. This moves the value toward "likely". Also the `files` comment quotes `if (!success && …)`; the code is `if (!callbacks(oc) && …)`.

Verdict entry 10: **FAITHFUL**, with C2 and C3.

## 8. Track E: the search table (flags E3, E4)

I read the four new tools.

- `bracketsmoke` (`tools/BracketSmoke/Main.lean`): the decision 54 harness, a table of 11 constant user programs (plus 2 that apply their `poll` in `poll` mode), 6 acquires, LCG schedules. `noPollOn` checks `UserNoPoll` on the whole table; `progOK` of `a0` per run. Sensitivity is real: every 10th run also runs `g + 2` (no release / no finalizer), 1,727 breaks; `poll` mode contains the CE-0140 program (id 13). Limit: the input space has only 847 distinct inputs (`g = 0`: 6 × 11 × 11 = 726; `g = 1`: 11 × 11 = 121). "200,000 random inputs and schedules" is mostly schedule variety. I corrected the table.
- `lawsmoke`: random closed trees (depth 3 or 4, 7 leaf and 6 node kinds), exact outcome sets via `checkEqvP`/`checkNotEqvP`, bound 3000 states; both law sides as in `Props/IO/MonadCancelLaws.lean`. The sensitivity check (`uncancelable(_ => fa)` vs `fa`, 41 + 18 differ) shows the comparison can see a difference; it is not a wrong law mirror. Acceptable; inconclusive 1–5 % is reported.
- `latchsmoke`: a port of `test/Phase7/LatchSmoke.lean`; it has wrong functions (line 308), but only without `v0`. Both search runs used `v0`, so the search printed no sensitivity line. The article said it did. C4.
- `memosmoke`: prints done, stuck (v0, CE-0030 family), stuck (fixed twin), `getsAgree` violations and the counter maximum. It has no wrong function for `getsAgree` or `atMostOnce` (the header copied from the test file says "and wrong-function tests"; the executable does not have them). The article said it prints its own sensitivity check. C4.
- **E3 (qsmoke seed 101 pre-merge).** No impact: `qsmoke` (`tools/QSmoke`) has no `tryTakeN` op, and the track Q `std.Queue.*` entries have none. The merge added only an unreachable closure namespace. Both seeds test the same entries with the same code paths.
- **E4 (restart, smaller bounds).** The numbers in the table are the bounds that ran, so the table is honest. But the overview sentence "at larger bounds and new seeds than the owning track used" is false for two rows: `qsmoke` (600 and 300 per seed, owner 1500 × 30) and `dqsmoke` (3000 and 1500 cases, owner 3 × 6000). These rows add new seeds only. I corrected the overview.
- Count check: the row counts add to 94; the registries have 89 + 5 open entries (I counted the `status :=` values). The gap list (8 entries) is honest. Logs are not kept (session `/tmp`); the numbers are copied into the raw note, which is the only record. N8: keep tool logs in `raw/` next time.

## Blockers

None.

## Conditions

- **C1** (gate): CI green on `e37a72d` (run `49321602532`, `queued` at review time, read-only `gh run list`), including lean_lib `TwinChecks` (`DequeueTakeNFixed`, `PollInFinalizerFixed`) and the `heavy-proofs` jobs for `DequeueTwin` and `RacePairReport`. `RacePairReport` needs 13.7 GB: if the runner runs out of memory, report it; do not change a gate. The orchestrator must confirm C1 before batch 8.2 starts.
- **C2** (CE-0141 record, before the Phase 8 gate): (a) issue #3151: state "closed 2022-09-24", title "Allow configuration of unhandled fiber error messages", and that it led to `reportUnhandledFiberErrors` (`d4945c6a71`); (b) `maybe_intended`: add the commit `1b503eeda7` "Implemented unhandled error reporting for orphan fibers" and that a race loser is not an orphan (it has the race callback); keep "possible" or change to "likely", with the reason; (c) `files` comment: `!callbacks(oc)`, not `!success`.
- **C3** (CE-0141 fixed twin, decision 39, before the Phase 8 gate): either a Lean fixed twin (for example a `Config` field or a race-callback variant in `Model/Step.lean` that answers "not handled" once the race is decided) with a kernel or `TwinChecks` check that the twin reports `E7` on the refuting input, or a recorded project decision (wiki) that a runtime-level fix may be argued, with its reason and the precedents CE-0003 and CE-0121.
- **C4** (search evidence, before the Phase 8 gate): run `lake exe latchsmoke` once without `v0` (for example 1500 runs) and record its wrong-function line in `wiki/methodology/phase8-search.md`; for `memosmoke`, add a wrong function for `getsAgree`/`atMostOnce` or record that the search had none for these two entries (the owner's `test/Phase6/MemoizeSmoke.lean` has them).
- **C5** (`*.noPoll`, before the Phase 8 gate): add a `bracketsmoke` mode with user code that applies `poll` only in a body, never in a finalizer (pool 1..11 and 14), run it, and record the result; in both `*.noPoll` registry notes, say that the class excludes user code that applies any `poll` (also in a body), and name the harness wrong functions `g = 2`, `g = 3`. Change "it holds for most user code" in `Props/Phase8/PollInFinalizer.lean` to a correct sentence.

## Notes

- N1 (low, F1): CE-0121 title: add `Queue.bounded` outside 2..65533.
- N2 (low): `std.Queue.noLossTakeN` has no Lean fixed twin of the `Queue` loop (`QueueFactory.takeNLoopIO`); `DequeueTakeNFixed` covers the `Dequeue`/`PQueue` loops, and `BaseBoundedAsyncQueue#tryTakeN` is a real atomic twin in the same statement domain. By reading the same fix applies. Not required.
- N3 (medium): CE-0140 effect (2) (outside `cancel` never returns) has no Lean statement; consider an open "cancel returns" property.
- N4 (low): the CE-0140 fixed twin `specMaskModel` is option (b) of `possible_fix`, wider than option (a).
- N5 (low, F3): add to CE-0121 `likelihood`: `Dispatcher.scala:567` calls `tryTakeN(None)` inside `Ref#flatModify` (`K/Ref:123-124`, whole call masked), so Cats Effect's own caller loses nothing.
- N6: E3 has no impact (section 8).
- N7 (low): `MaskedEndSucceeded.lean` could add the `start`/`join` form of the IOSuite test.
- N8 (low): keep smoke-tool logs in `raw/`, not only in session `/tmp`.
- N9: confidence 0.85. Mirrors are spot checks plus difftest counts; kernel facts come from reading the theorem files, not from a build; CI was not finished.
