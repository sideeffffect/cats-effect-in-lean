# Review batch 32 (2026-12-16): Phase 8 batch 8.12 gate (tracks N7 and Q7)

Reviewer: independent agent. It did not write the code. It read the diff `b673475..3ad2cc1` (`Registry.lean`, `RegistryHeavy.lean`, `lakefile.lean`, `CatsEffectInLean.lean`, `inventory/inventory.csv`, `tools/DispRuns/gen.py`, `bugs/CE-0147.yaml`, `reproducers/CE-0147/Repro.scala`, `spikes/queue-async-seq/README.md`), `Std/Dispatcher.lean` (diff and the `promBody`/`promBodyF` cases of `call`), `Props/Phase8/DispatcherFuture.lean`, `Proofs/Phase8/DispatcherFuture.lean`, `Proofs/Phase7/DispatcherRuns/R35.lean` (and the head of `R35S1`), `Props/Phase7/Dispatcher.lean` (harness, `Hyp`, `cancelInp`, statement 8), `Model/Sched.lean` (time moves only when nothing is ready), `Props/Phase7/Queue.lean` (`AsyncKeep`, `AsyncAny`, `ruleOf`, `SeqSpec`), `Std/QueueAsync.lean` (header: sequential consistency), `Proofs/Phase8/QueueDecA.lean`, `QueueAsyncFam.lean` (chain list and header), `QueueAsyncSpec.lean`, `QueueConcChild.lean` (`BlkW`, `BlkD`, `Blk1D`, `Disp`), the diffs of `QueueConcCore.lean` and `QueueConcSpec.lean`, the raw notes of tracks N7 and Q7, the wiki changes, and the Scala source at `v3.7.1` (`~/Projects/cats-effect`, read only, HEAD `eb0cc258` not changed). It did not run a build, Lean, a test, sbt, scala-cli or the difftest. Read-only commands only: `git log`/`git diff`/`git show`; `gh run list`/`gh run view` on this repository; `gh issue view 2448`, `gh issue view 3396`, `gh search issues`/`gh search prs` on `typelevel/cats-effect`.
Reviewed commit: `3ad2cc1`. Range: `b673475..3ad2cc1` (build fixes `87de725`, `f2588b9`; track Q7 `64e6649`, `c1f05a2`, `bc582c6`, merge `efc4686`; track N7 `95291ee`, merge `56bf8ba`; merge `3ad2cc1`).
Rubric: `AGENTS.md` sections 5 and 6 (MIRROR, PROPERTY, SETTLED, wrong-function test; when unsure, the answer is no); decisions 27, 53, 58, 59; review batch 31 (conditions C1–C2, notes N1–N6).
Abbreviations: `DP` = `std/shared/src/main/scala/cats/effect/std/Dispatcher.scala`, `Q` = `std/shared/src/main/scala/cats/effect/std/Queue.scala`, `IOS` = `core/shared/src/main/scala/cats/effect/IO.scala`, `P8` = `CatsEffectInLean/Proofs/Phase8/`.

## Summary

| # | Entry | Status | MIRROR | PROPERTY | SETTLED | Wrong function | Verdict |
|---|---|---|---|---|---|---|---|
| 1 | `std.Dispatcher.canceledFutureFails` (new) | refuted (CE-0147) | yes (variant 0 unchanged; fixed twin 33 only adds code) | yes (statement 8 harness; promise from the `IO` twin and the no-hang invariant) | yes by reading (type exact; kernel runs R29/R35; CI build pending: C1) | fixed twin 33 meets it on the refuting input; v5, v7 break it; "always fail the promise" meets it (N3) | **FAITHFUL** |
| 2 | `std.Queue.Async.seqSpec` (status change) | proven | yes (real `QueueAsync` chains, real decoder equations, `Blk1D` matches `IOCont` blocking) | yes (statement unchanged; `AsyncAny` = the factory's routing to the `Async` classes) | yes by reading (type exact; CI build pending: C1) | statement unchanged: `QueueBatteryAsync` (18 rows) still breaks it | **FAITHFUL** |

This batch: 2 rows judged: 2 FAITHFUL (1 proven, 1 refuted). No inventory row moved `todo` → `modelled`. Four `modelled` rows got the new entry id in their last column; all four are in the entry's `rows`.
Audit (recounted from both registries, `status :=`): 127 entries, 9 proven, 26 refuted, 92 open (`Registry.lean` 110: 2/21/87; `RegistryHeavy.lean` 17: 7/5/5). Matches the expected count (review 31: 126/8/25/93; +1 refuted N7 row; `std.Queue.Async.seqSpec` open → proven and moved to `RegistryHeavy.lean`). New bug record: CE-0147.
Blockers: none. Gate batch 8.12: **PASS on conditions C1, C2** (section 6).

---

## 1. Track N7: `std.Dispatcher.canceledFutureFails` (CE-0147)

### MIRROR

- Track flag (a): **variant 0 is unchanged.** The diff of `Std/Dispatcher.lean` adds: the error `cancelExErr` (code 9000005), the constructor `E.promF` (closure tag 16 in `effNs`, a new tag; tags 0–15 unchanged), the constructor `DL.promBodyF` (tag 58; tags 0–57 unchanged), their `toVal`/`ofVal?`/`ofFields` cases, the `eIO` case of `promF`, the `call` case of `promBodyF`, and in `innerEff` the line `let action := (if c.v == 33 then E.promF st src res else E.prom st src res).toVal`. For `v = 0` this is `E.prom st src res`, the old value. No existing case changed. The doc comment of the variants gets one sentence.
- `DL.promBody` (variant 0) mirrors `promisory` (`DP:300-321`): `uncancelable`, then `poll(fe.guarantee(completeState))`, then `redeemWith` (`DP:316-319`) through `attempt` + `redeemK`. There is no `onCancel` and no `guaranteeCase`, as in the source. Mirror judged FAITHFUL in Phase 7 (track P7D, reviews 16–17).
- `DL.promBodyF` (twin 33) wraps the polled region in `.onCancel (…) (.delay (DL.complete res (.left (.err cancelExErr))))` inside `attempt`: `poll(fe.guarantee(completeState)).onCancel(fail).redeemWith(…)`. This is the possible fix of the record. The twin covers only the `Running` path; see N2.
- Citations at `v3.7.1` checked with `git show v3.7.1:<path>`: `DP:62-66` (Scaladoc), `:300-321` (`promisory`), `:316-319` (`poll` and `redeemWith`), `:343-349` (`Unstarted` → `CancelRequested`), `:351-356` (`Running`: `inner(cancel, latch, true)`), `:422-430` (the started task finds `CancelRequested` and runs `cancelF`), `:453-454` (worker skips a `CancelRequested` task), `:615-621` (`Executor.parallel`: `supervise(task).flatMap(fiber => registerCancel(fiber.cancel))`), `IOS:1092-1102` (twin: `p.failure(new CancellationException("The fiber was canceled"))`). All correct. Minor wording: the record says the `Unstarted` path "removes the task"; it sets `CancelRequested` and the worker skips the task (N2).
- Inventory rows: `std.Dispatcher.unsafeToFutureCancelable` (`DP:66`), `std.Dispatcher.parallel#2` (`DP:165`), `std.Dispatcher.Worker.run` (`DP:411`), `std.Dispatcher.Executor.parallel` (`DP:615`): each was `modelled`, each now also names `std.Dispatcher.canceledFutureFails`, and each is in the entry's `rows`. Each is mirrored in `Std/Dispatcher.lean` (Phase 7). Answer: **yes**.

### PROPERTY

- Sources: (a) the twin with the same name and signature, `IO#unsafeToFutureCancelable` (`IOS:1092-1102`), fails its `Future` with `CancellationException` when the fiber is canceled; (b) the no-hang invariant: a `Future` that never completes hangs every caller that awaits it. Scaladoc `DP:62-66`: the `Future` "holds the result of its evaluation". Both valid.
- Track flag (d), harness and quantification. `dispCanceledFutureFailsV v` quantifies over every `UserEnv`, map order `ho`, `aw`, worker count `n`, `wc`, sleep list `ds` with `∀ d ∈ ds, 1 ≤ d`, `Hyp ho n (cancelInp ds) u` (the shared Phase 7 hypotheses: map order, `1 ≤ n`, well-formed user programs, modes and submitters in range), every fuel and every `PChoice` list; conclusion on every run that is done: `futFailed … j = true` for each task `j`. The inputs are exactly those of statement 8 (`dispCancelStopsV`), with `par = true` fixed (as statement 8). `cancelInp`: the body submits each task with `unsafeToFutureCancelable`, waits until it started, calls its cancel action and waits for the cancel `Future`. No hypothesis assumes away the interesting case.
- `futFailed` reads harness cell 6 (`pair (ref result) cancel` of task `j`) and the promise cell `pair forget (some (left (err _)))`. Only the harness holds these cells (decision 56, `dispLib`), so user code cannot fake the result.
- The statement asks for a **failure**, not only a completed `Future`. This depends on the design of statement 8: the cancel lands before the sleep (`d ≥ 1`) ends, because time moves only when nothing is ready (`Model/Sched.lean:28-32`, `:200-201`). Statement 8 (`std.Dispatcher.cancelStops`) is still open, so this is not proven for every schedule. The refutation does not depend on it: R29 shows a pending promise (`pair (bool false) none`), so the weaker no-hang form ("completed") is refuted by the same run (N3).
- Public API: `Dispatcher.parallel`, `unsafeToFutureCancelable`, the returned cancel action. Reachable. The input is the ordinary use of the API (one task, external cancel after the start). Answer: **yes**.

### SETTLED

- `dispCanceledFutureFails_refuted : ¬ dispCanceledFutureFails`: exactly the negation of the registered `prop` (`RegistryHeavy.lean:289-293`). The proof instantiates the statement at `u`, `id`, `aw = true`, `n = 1`, `ds = [1]`, `hyp_xcan 1` (via `hyp_of`, `decide +kernel`), fuel 389, schedule `[]`; `ce0147_future_pending` gives halt `done (succeeded ())`, status 3 and `futFailed = false` from `R29.obs`, `R29.eq_fin` and the kernel fact `r29_last` (`decide +kernel` on the last chunk). Sound by reading.
- No forbidden construct in `Props/Phase8/DispatcherFuture.lean`, `Proofs/Phase8/DispatcherFuture.lean`, `R35*.lean`, `Std/Dispatcher.lean` (`grep`: no `sorry`, `admit`, `native_decide`, `bv_decide`, `ofReduceBool`, `axiom`, `implemented_by`, `extern`, `skipKernelTC`, `partial def`).
- `DispatcherFuture` is a `HeavyProofs` root (`lakefile.lean:176`) and in `heavyModules` (`RegistryHeavy.lean:103`); R35 is built as its import. CI has not built it yet (no CI run has finished on a commit with `95291ee`): C1.
- Bug record and reproducer: section 3. Answer: **yes** (by reading; C1 must confirm the build and the axioms).

### Wrong-function test

- Fixed twin 33 (R35, 393 micro-steps, same input and schedule): root done `Succeeded(())`, status 3, promise `left (err cancelExErr)` (`twin33_future_failed`). So the refutation comes from the missing `onCancel`, not from a statement that correct code cannot meet. One input only; acceptable for a refuted row.
- Variant 5 (the cancel action raises, R30) and variant 7 (the cancel action drops the request, R31): the task runs to its end and the promise holds a success; both break the statement (`canceledFuture_v5`, `canceledFuture_v7`, kernel). Never complete: the v3.7.1 refutation.
- Limit: a variant that always fails the promise (also on success) meets this statement. No Dispatcher statement checks the value in the `Future` on success (statements 1–8 read status cells only). For a refuted row this does not weaken the refutation; a success companion is a good next step (N3). **pass**.

Verdict entry 1: **FAITHFUL** (refuted, CE-0147).

## 2. Track Q7: `std.Queue.Async.seqSpec` (proven)

### MIRROR

- The statement and the harness did not change: `git diff b673475..3ad2cc1 -- CatsEffectInLean/Props CatsEffectInLean/Model` shows only the new N7 file; `CatsEffectInLean/Std` only the N7 change. `asyncSeqSpec = SeqSpec AsyncAny` runs `rootIO k [s] [] (.join [0])` (judged in earlier batches).
- Track flag (a), sequential consistency. `Std/QueueAsync.lean` (header) says that each user call (one `F.delay` thunk) is one atomic step, that `UnsafeBounded` (`Q:1014-1188`) and `UnsafeUnbounded` are lists, and that "a proof is only about the sequentially consistent subset". This is decision 59 and was judged before. The registry note says the same ("the proof is about the sequentially consistent subset of the JVM runs"). Honest. For this statement the restriction is small: in the harness only one fiber uses the queue at a time (the child runs the script; the root drains only after the join, which orders memory), so the lost behaviours are the internal CAS states of one thunk, which no other fiber can see. The spike on the default runtime (10885/10885) agrees.
- Op chains (`P8/QueueAsyncFam.lean`): every chain is `fsym_run_q n` over `cBL o … (T0 …)` with the real environment, from the real `QueueAsync` code; the object id `o` is free with the decoder equations `DecA o k cap 0` / `DecU o 0` (`QueueDecA`), and `asyncSeqSpec_proven` discharges them with `decA_bObjId`, `decU_uObjId` (proved by unfolding the real `Obj.ofId?` and `famOf`). The same `o` unifies with the root chain (`root_init_bounded_A0`, `root_init_dropping_A0`, `root_init_unbounded_A0`). Same method as review 31 (generic `outcomes_of_child`, obligations on real `MStep`s).
- Track flag (c), `Blk1D`. At `v3.7.1`: `BaseBoundedAsyncQueue.take` blocks with `F.cont` (`Q:635`), `BoundedAsyncQueue.offer` with `F.async` (`Q:803`), `UnboundedAsyncQueue.take` with `F.asyncCheckAttempt` (`Q:907`). For `IO` all three are one `IOCont` (`IOS:1353-1368`, `:1418-1431`, `:1548-1549`): one cont cell, no `Deferred`, no fiber handle. `Blk1D` has chain `hA` (to the cont-cell allocation) and `hB` (to `EndFiber`), and `dF` proves `BlkW` with `w.H.handles ≤ …` by `Nat.le_of_eq rfl` (handles unchanged). `var received`/`result`/`succeeded` (`Q:630-631`, `:800`, `:903-904`) are child-owned Ref cells (`QueueFamL.cBL`), not shared-list allocations. Correct.
- Cells as a list: `ChildI.sv : List Val → List Val`; `QueueFamL.cBL` replaces `cBV`; the Async objects have 3 cells (buffer, takers, offerers; `Q:603-606`) or 2 (unbounded; `Q:875-876`). The child owns all of them (`TrC`), as the single cell in Q6.
- Inventory: the row's `rows` list is byte-identical to the one at `b673475` (`md5sum` of the line). All rows were `modelled` before. Answer: **yes**.

### PROPERTY

- The statement did not change and was judged FAITHFUL as a statement in earlier batches.
- Track flag (b): `AsyncAny k` = `bounded cap` or `dropping cap` with `1 < cap < asyncLimit` (`asyncLimit = 65534`, `Std/QueueFactory.lean:42`), or `unbounded`. These are not extra assumptions: they are the factory's own routing. `Q:74-91`: `bounded(cap)` takes `boundedForAsync` only if `1 < capacity && capacity < Short.MaxValue.toInt * 2` (= 65534) and `F` is `Async`; `cap = 1` and `cap ≥ 65534` go to `boundedForConcurrent` (covered by `concSeqSpec`, `ConcAny`); `cap = 0` goes to `synchronous` (also `ConcAny`). `dropping(cap)` (`Q:196-200`): `assertPositive`, then the same range for `DroppingAsyncQueue`. `unbounded` with `Async` is `UnboundedAsyncQueue` (`Q:160-167`). So `Queue.bounded(0)`/`(1)` cannot build a `BoundedAsyncQueue`; the cap 0/1 cases are excluded by the factory, not assumed away. The proof rewrites `ruleOf (.bounded cap)` to `.block cap` with `simp [ruleOf, ruleB]; omega` from `1 < cap`: correct (`ruleOf (.bounded 0) = .sync`). Answer: **yes**.

### SETTLED

- `asyncSeqSpec_proven : CatsEffectInLean.Props.Phase7.Queue.asyncSeqSpec`: the theorem type is exactly the registered `prop` (`RegistryHeavy.lean:310-312`). The case split on `AsyncAny` covers the three kinds; each case is `outcomes_of_child` with the real root chain and the real decoder equations.
- Track flag (d): `concSeqSpec_proven` still has type `Props.Phase7.Queue.concSeqSpec` (`QueueConcSpec.lean:288`), and the props file did not change. The diff of `QueueConcSpec` only changes `svA`/`svS` to singleton lists, `cBV` to `cBL`, and wraps the blocking cases in `.inr (.inl …)` for the new third `Disp` case. The Q6 theorem is unchanged in meaning.
- No forbidden construct in `QueueFamL`, `QueueAsyncFam`, `QueueAsyncSpec`, `QueueDecA`, `QueueConcCore`, `QueueConcChild`, `QueueConcSpec` (`grep`).
- Wiring: `QueueFamL`, `QueueAsyncFam`, `QueueAsyncSpec` are `HeavyProofs` roots (`lakefile.lean:179-181`) and in `heavyModules` (`RegistryHeavy.lean:106-108`); `QueueDecA` (light) is imported by `CatsEffectInLean.lean:9`. CI has not built them yet: C1.
- Real library: the spike `spikes/queue-async-seq` (bounded 2, 3, 4, 65533; dropping 2, 3; unbounded; 1555 scripts of length ≤ 4) agrees under FIFO, `TestControl` (2 seeds) and the default runtime on v3.7.1 and series/3.x (copied from the README, not re-run). This meets the rule "test a proven statement against the real library". Answer: **yes** (by reading; C1 must confirm the build and the axioms).

### Wrong-function test

- The statement did not change, so the battery `QueueBatteryAsync` (`BoundedAsyncQueue`, 18 rows: drop, double, LIFO, always block and similar) still breaks it. A proof cannot make a statement hollow. **pass**.

### Note on `std.Queue.twinSeq`

- Still `open` (`Registry.lean:760-771`). The new Q7 sentence names the three remaining gaps: the progress lemma (a halting run of each side), the lemma that every emitted value is a harness event, and the unbounded-pair argument (`ruleOf` gives `block intMax` to `unboundedForConcurrent` and `unbounded` to `unbounded`). These are the gaps of review 24 N3 and review 25 N2. Accurate.
- The `Async.seqSpec` note keeps the older "ring-buffer invariant" sentence in the history, after "History before batch 8.12 (the Open sentences are superseded)" (review 31 N3 form). Acceptable.

Verdict entry 2: **FAITHFUL** (proven).

## 3. CE-0147 bug record, reproducer, rejected candidates

### Bug record and reproducer

- Required fields present: `id`, `title`, `priority` (low), `kind` (liveness), `area`, `files`, `functions`, `summary`, `likelihood`, `maybe_intended`, `reproducer`, `output` (v3.7.1, series/3.x, series/3.7.x), `expected`, `promised_by`, `cause`, `possible_fix`, `duplicates` (with queries), `lean`.
- Reproducer `reproducers/CE-0147/Repro.scala`: pinned `cats-effect:3.7.1`; (A) `parallel(await = false)`, `never`, cancel after start; (B) `parallel(await = true)`, `sleep(200 ms)`, cancel after start, then 500 ms more (past the sleep end); (C) self-cancel; (T) the `IO` twin. `state` waits 2 s with `Await.result`. The verdict line uses (A), (B), (T) and is the last statement of `main` (`REPRODUCED CE-0147` / `NOT REPRODUCED CE-0147`). Recorded outputs: `REPRODUCED CE-0147` on all three versions (copied from the record, not re-run). The `Unstarted` path (cancel before the worker starts the task) is not in the reproducer and not in the Lean run; it is claimed from reading `DP:343-349`, `:453-454` only. The reading is correct, but the record should say so (N2).
- Track flag (b), correction of track P7D. `gh issue view 2448 -R typelevel/cats-effect`: "Make dispatcher safer", open since 2021-10-21, author `Baccata`, no labels, no milestone. The three points are: algebraic product components lost, algebraic coproduct components (`EitherT`, `OptionT`) that keep the dispatch call from returning, and "self cancellation of dispatched computations prevent the dispatch call from ever returning". An external cancel through the cancel token is not named. **The correction is right**: #2448 covers only scenario (C). Two overstatements in the record: `promised_by` calls #2448 a defect list of the "maintainers", and `maybe_intended` says "the maintainers called it hard (2022-06-19: 'requires a lot more thought')". The issue is by a user; the 2022-06-19 comment (`djspiewak`) takes the issue out of 3.4.0 because the OP's mechanism ("algebraically splitting effect layers") needs more thought, not the self-cancel point (N1).
- Duplicates. My own read-only searches (`gh search issues --repo typelevel/cats-effect`): "unsafeToFutureCancelable future never completes", "Dispatcher cancel result future", "Dispatcher CancellationException", "promisory": 0 results each; `gh search prs` "Dispatcher cancel future": 0 results. Agrees with the record.
- Track flag (c), `maybe_intended: Partly` and priority. Honest. The Scaladoc is silent about the `Future` after a cancel; the twin with the same name fails it; no test reads it. "Partly" is fair because the self-cancel half is a known open design issue and a maintainer might call the external cancel "the token stops the effect, the `Future` is not promised". Priority low: the hang needs code that cancels and then waits for (or registers on) the result `Future`; with `sequential` a running effect is not canceled at all. Not inflated.
- `possible_fix`: `onCancel` with `tryFailure` in `promisory` and the same in the `Unstarted` path. Correct and minimal; `tryFailure` is needed because `completeState` and the cancel race.

### Rejected candidates

- **F (finalizer that throws for `Errored` replaces the error).** Not filing is defensible: no leak, the documented equivalence `io.guaranteeCase(f) <-> IO.unit.bracketCase(_ => io)((_, e) => f(e))` (`IOS:517`) holds (F1 and F7 agree), and the kernel default agrees (F2k). Two corrections. (1) The precedent "track N5 A4 class" is the eager `finalizer(Outcome.canceled)` call (`IOS:525`), a different class. The closer precedent is track N row N3 (`IO#guaranteeCase` vs kernel, "deliberate (reported only by IO)"; commits `40a7dde791`, `4764d05e48`, 2024-08-22, "Add reportError helper and use it for onError"). (2) Those commits show the intent: keep the primary error and report the finalizer's error (`IOS:527`, `finalizer(Outcome.errored(e)).reportError`). A finalizer function that throws bypasses `.reportError` (E1 lost, E2 not reported), while one that returns `raiseError(E2)` keeps E1 and reports E2 (F2). `IO` otherwise treats a throw in a user function like `raiseError`. So F1 vs F2 is a twin disagreement inside one method. The "Java `finally`" reason does not answer it. Recommendation: record the throw-vs-raise asymmetry as a low candidate for a later round, or state why the reportError intent does not apply (N4).
- **T (timeout of a masked self-cancel).** `gh issue view 3396`: "Timeout on a canceled IO", closed 2023-02-25; it shows `IO.canceled.timeout(3.seconds)` waiting for the deadline and `timeoutAndForget` never returning. Duplicate, correct.
- **A1–A12, T0, T5, D4.** The probe table claims match the documented behaviour of `async` (first callback wins, `null` gives `NullPointerException`, a late callback is ignored), `cont`, `fromFuture`/`fromFutureCancelable`. No objection.

## 4. Inventory and registry

- No row `todo` → `modelled`. Four `modelled` rows (`std.Dispatcher.unsafeToFutureCancelable`, `std.Dispatcher.parallel#2`, `std.Dispatcher.Worker.run`, `std.Dispatcher.Executor.parallel`) list the new entry id; each is in the entry's `rows` (section 1).
- `std.Queue.Async.seqSpec` moved from `Registry.lean` to `RegistryHeavy.lean` with the same `rows` and `prop`.
- Build fixes `87de725`/`f2588b9` (unescaped quotes in the Q6 note): string-only change of `RegistryHeavy.lean`.

## 5. Review 31 conditions and CI (state at 2026-12-16 04:20 UTC)

| Run | Workflow | Commit | State |
|---|---|---|---|
| `49698787403` | CI | `8d93d3d` | in progress; "Lean build and proof checks", "Wiki lint", "Inventory check", "Forbidden proof escapes", heavy module jobs so far: success; **"Difftest runner (Scala)": failure** (log not available while the run is in progress; cause not known); "Heavy proofs audit": in progress |
| `49701738845` | CI | `b673475` | cancelled |
| `49713599025` | CI | `56bf8ba` (N7) | cancelled |
| `49715771495` | CI | `3ad2cc1` | pending |
| `49651455308` | Paranoid (heavy), sharded | `20983d5` (branch `track-k2`) | still in progress; not merged |

- **C1 (review 31) open**: no green CI on a commit with `8d93d3d`; its Difftest job failed. Replaced by the new C1, which must also find the cause of that failure.
- **C2 (review 31) open**: no paranoid run on a commit with `8d93d3d`; the K2 sharded workflow is not merged. Replaced by the new C2.
- Review 31 notes: N1, N2 done (`bugs/CE-0145.yaml`, `CE-0146.yaml`, per the batch 8.12 start log entry). N3 done (both queue notes now have "Status: PROVEN …; History …"). N4, N5 still apply. N6 closed.

## 6. Gate judgment

**Batch 8.12: PASS on conditions C1, C2.** No blocker. Track N7 found CE-0147: `Dispatcher#unsafeToFutureCancelable` never completes the result `Future` of an effect that its own cancel action stops, while the `IO` twin fails it with `CancellationException`; the change to `Std/Dispatcher.lean` leaves variant 0 unchanged, the statement uses the statement 8 harness with no extra hypothesis, the refutation, fixed twin 33 and wrong functions are kernel facts, and the record and reproducer meet section 6 of `AGENTS.md`. The correction of track P7D (#2448 is only the self-cancel case) is right. Track Q7 proved `std.Queue.Async.seqSpec` for all `AsyncAny` kinds with the Q6 coupling proof, real chains and real decoder equations; `AsyncAny` is the factory's routing; `Blk1D` matches the `IOCont` blocking of the Async queues; the Q6 theorem did not change. Both verdicts depend on C1 for the build and the axiom check.

## Blockers

None.

## Conditions

- **C1** (batch 8.12 gate; replaces review 31 C1): CI green on `3ad2cc1` (run `49715771495`) or on a later commit that contains it (a run cancelled by a newer push does not count; any later green commit does): "Lean build and proof checks" (`QueueDecA`, `Props/Phase8/DispatcherFuture`), "Difftest runner (Scala)" (self-test **within its 60 s bound**), "Heavy proofs audit" (`DispatcherFuture` with R29/R30/R31/R35, `QueueFamL`, `QueueAsyncFam`, `QueueAsyncSpec`; the printed axioms of `dispCanceledFutureFails_refuted` and `asyncSeqSpec_proven` are a subset of `propext`, `Classical.choice`, `Quot.sound`), inventory and wiki checks. Record the cause of the Difftest failure of run `49698787403` (log line). If it is the sbt boot lock again, rerun; do not change the job or the bound. If a heavy module fails, the verdict of its row is HOLLOW (not settled) until fixed.
- **C2** (replaces review 31 C2): one `paranoid.yml` run and one sharded `paranoid-heavy.yml` run (after the review of the track K2 workflow) on a commit that contains `3ad2cc1`, so with the four new heavy modules; record each kernel's result in `raw/`. A kernel that rejects a constant is a blocker. A coverage-check failure or a timeout: record it with the log line; fix the tool, not the check.

## Notes

- N1 (low): `bugs/CE-0147.yaml` overstates #2448. `promised_by` "Issue #2448 (open, maintainers)" and `maybe_intended` "the maintainers called it hard (2022-06-19: 'requires a lot more thought')": the issue is by a user (`Baccata`, no labels, no milestone); the 2022-06-19 comment takes the issue out of 3.4.0 because the OP's mechanism (splitting effect layers) needs more thought. Write: "open issue by a user; a maintainer removed it from the 3.4.0 milestone because the proposed mechanism needs more thought".
- N2 (low): the `Unstarted` path (cancel before the worker starts the task, `DP:343-349`, `:453-454`) is claimed from reading only: no reproducer scenario, no Lean run, and fixed twin 33 changes only the `Running` path. Say "by reading" in `summary`/`cause`, or add a reproducer scenario (for example a `sequential` dispatcher whose worker is busy, then a cancel of the queued task). Also: the `Unstarted` path does not "remove" the task; it sets `CancelRequested` and the worker skips it.
- N3 (low): the statement asks for a failed `Future`. Its truth for correct code over all schedules relies on statement 8 (`std.Dispatcher.cancelStops`, open). The no-hang invariant needs only "completed", and R29 refutes that form too. A variant that always fails the promise meets the statement, and no Dispatcher statement checks the `Future` value on success. Next step: a success companion ("the `Future` holds the value of a task that is not canceled") with wrong function "always fail".
- N4 (low): track N7 row F cites "track N5 A4 class"; the closer precedent is track N row N3 (`40a7dde791`, `4764d05e48`). The `reportError` intent (keep the primary error, report the finalizer's) is bypassed by a finalizer function that throws (F1: E1 lost, nothing reported) but not by one that raises (F2). Record this throw-vs-raise asymmetry as a low candidate for a later round, or state why it is not a defect.
- N5 (info): `wiki/log.md` has no blank line between the track N7 and the track Q7 entries. Keep the format in the next entry.
- N6: confidence 0.85. Facts come from reading code, diffs, `gh` output and the Scala source, not from a build. No CI run has built the new heavy modules yet. Reproducer outputs and the spike results are copied from the record and the README, not verified.

## Metrics

- This batch: 2 rows judged: 2 FAITHFUL (1 proven: `std.Queue.Async.seqSpec`; 1 refuted: `std.Dispatcher.canceledFutureFails`).
- Phase 8 (reviews 21–32): 34 distinct rows judged: 34 FAITHFUL (6 proven, 14 refuted, 14 open), 0 HOLLOW (review 31 count plus 1 new row; the Async row, judged as open in reviews 24–29, moves from open to proven).
- Registry (all phases): 127 entries; 9 proven, 26 refuted, 92 open (recounted).
- Inventory: no row `todo` → `modelled`; 4 `modelled` rows list the new entry.
- Bug records: CE-0147 new (CE-0148..CE-0159 unused).
- Real library (from the README): `spikes/queue-async-seq` 10885/10885 FIFO, 21770/21770 `TestControl`, 10885/10885 default runtime, v3.7.1 and series/3.x.
