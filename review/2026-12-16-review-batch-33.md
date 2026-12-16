# Review batch 33 (2026-12-16): Phase 8 batch 8.13 gate (tracks Q8 and N8)

Reviewer: independent agent. It did not write the code. It read the diff `7715b99..0347a04` without the track K2 workflow files (K2 had its own review): `Registry.lean`, `RegistryHeavy.lean`, `lakefile.lean`, `Std/Dispatcher.lean` (diff), `Props/Phase8/DispatcherValue.lean`, `Proofs/Phase8/DispatcherValue.lean`, `DispatcherValueCommon.lean`, `Props/Phase8/DequeueZeroFifo.lean`, `Proofs/Phase8/DequeueZeroFifo.lean`, `Proofs/Phase8/MultiFiberProg.lean`, `QueueProg.lean` (header, `goodResR_of_mStep`, `theProg`, `exists_run_of_child`), `QueueTwinSeq.lean`, `Props/Phase7/Queue.lean` (`twinPairs`, `SameResults`, `twinSeq`), `Model/Step.lean:1125-1162` (auto-yield), `bugs/CE-0147.yaml` (diff), `bugs/CE-0148.yaml`, `reproducers/CE-0147/Repro.scala` (diff), `reproducers/CE-0148/Repro.scala`, `spikes/queue-twin-seq/README.md`, `inventory/inventory.csv` (diff), `QUESTIONS.md` (diff), the raw notes of tracks Q8 and N8, the wiki changes, and the Scala source at `v3.7.1` (`git -C ~/Projects/cats-effect show v3.7.1:<path>`; HEAD of that checkout not changed). It did not run a build, Lean, a test, sbt, scala-cli or the difftest. Read-only commands only: `git log`/`git diff`/`git show`/`git merge-base`, `grep`; `gh run list`/`gh run view` on this repository.
Reviewed commit: `0347a04`. Range: `7715b99..0347a04` (track N8 `321f0ac`, `0addcfe`, `8c7c932`; track Q8 `98d354c`; merges).
Rubric: `AGENTS.md` sections 5 and 6 (MIRROR, PROPERTY, SETTLED, wrong-function test; when unsure, the answer is no); decisions 27, 28, 53, 58, 97, 98; review batch 32 (conditions C1–C2, notes N2–N4).
Abbreviations: `DP` = `std/shared/src/main/scala/cats/effect/std/Dispatcher.scala`, `Q` = `std/shared/src/main/scala/cats/effect/std/Queue.scala`, `D` = `std/shared/src/main/scala/cats/effect/std/Dequeue.scala`, `QS` = `tests/shared/src/test/scala/cats/effect/std/QueueSuite.scala`, `IOS` = `core/shared/src/main/scala/cats/effect/IO.scala`, `P8` = `CatsEffectInLean/Proofs/Phase8/`.

## Summary

| # | Entry | Status | MIRROR | PROPERTY | SETTLED | Wrong function | Verdict |
|---|---|---|---|---|---|---|---|
| 1 | `std.Queue.twinSeq` (note change, new modules) | open | yes (statement unchanged; progress uses the real chains of Q6/Q7) | yes (statement); ordinary-script variant not stated (N1) | open; `open` is the correct status (false in the model, no reproducer possible) | `wLifo_twin_breaks` unchanged | **FAITHFUL** (statement) |
| 2 | `std.Dispatcher.futureHoldsResult` (new) | open | yes (variant 0 unchanged; Phase 7 harness with a value task) | yes (promise `DP:62-66`, twin `IOS:1092-1102`; no extra hypothesis) | open (witnesses R01, R04; smoke 0 violations) | v34, v35 break it (kernel); a "never run" variant meets it vacuously (N4) | **FAITHFUL** (statement) |
| 3 | `std.Dequeue.zeroCapacityFifo` (new) | refuted (CE-0148) | yes (track D mirror unchanged; citations correct) | yes (the CE test `QS:155-167` for every `k` and schedule) | yes by reading (type exact; kernel run k = 4; record and reproducer; CI pending: C1) | twins `Queue.synchronous`, `Queue.bounded(0)` meet it on k = 5; no Dequeue fixed twin (N3) | **FAITHFUL** |

This batch: 3 rows judged: 3 FAITHFUL (1 refuted, 2 open). No inventory row moved `todo` → `modelled`; 11 rows got a new entry id in their last column (6 Dispatcher rows `modelled`, 5 Dequeue rows `todo`).
Audit (recounted from both registries, `status :=`): 129 entries, 9 proven, 27 refuted, 93 open (`Registry.lean` 111: 2/21/88; `RegistryHeavy.lean` 18: 7/6/5). Matches the expected count (review 32: 127/9/26/92; +1 open `std.Dispatcher.futureHoldsResult`; +1 refuted `std.Dequeue.zeroCapacityFifo`). New bug record: CE-0148.
Blockers: none. Gate batch 8.13: **PASS on conditions C1, C2** (section 6).

---

## 1. Track Q8: `std.Queue.twinSeq` (open, false in the model)

### MIRROR

- The statement and the harness did not change (`git diff 7715b99..0347a04 -- CatsEffectInLean/Props/Phase7 CatsEffectInLean/Model CatsEffectInLean/Std/Queue*`: empty). `twinSeq` (`Props/Phase7/Queue.lean:579-581`) quantifies over `2 ≤ cap < asyncLimit`, the three `twinPairs` and every script; `SameResults` asks, for each run of one side, for a run of the other side with the same summary and the same `out`.
- `concProgress` and `asyncProgress` (`P8/QueueTwinSeq.lean`) call `QueueProg.exists_run_of_child` with the real child interfaces (`childA`, `childS`, `childB`, `childU`), the real dispatchers (`dispA`, `dispS`, `dispB`, `dispU`), the real decoder equations (`decQ_objId`, `decS_syncObjId`, `decA_bObjId`, `decU_uObjId`) and the real root start chains (`root_init_*_A0`) of tracks Q6 and Q7. All hypotheses of `exists_run_of_child` (`hcp`, `hdp`, `hok0`, `hst`) are discharged in each case. No new assumption.
- The Scala difference is real. `Q:101-103`: `unboundedForConcurrent = boundedForConcurrent(Int.MaxValue)`, a `BoundedQueue` that blocks the offer after `Int.MaxValue` elements. `Q:105-106`: `unboundedForAsync = new UnboundedAsyncQueue()`. `Q:160-167`: the public `unbounded` picks by instance. So the counterexample is not a model artefact. Reach through the public API: only `Queue.unbounded[F]` for an `F` that is `GenConcurrent` and not `Async`; for `IO`, `Queue.unbounded` always builds `UnboundedAsyncQueue` (N2).
- Answer: **yes**.

### PROPERTY

- The statement is a twin statement (source (a)), judged FAITHFUL as a statement in earlier batches. It is false only for scripts with more than `intMax` offers. The registry note says this and keeps the row `open`.
- `AGENTS.md` section 6: "If only an exotic input refutes a property, also state and settle the property for ordinary inputs." The track did not state a variant for scripts with fewer than `intMax` offers. The reason (the missing out lemma, about 40 lemmas) is true, but the rule asks for the statement too, and an open variant row would be the row that the project can settle. Not a blocker for this row (it is not refuted, so the rule's trigger is not met in the strict sense); N1.
- Answer: **yes** (statement).

### SETTLED

- `twinSeq_false_model : ¬ twinSeq` reads as sound. It instantiates `twinSeq` at cap 2, the pair `(unboundedConc, unbounded)` (in `twinPairs 2` by `simp`), script `List.replicate (intMax + 1) (.offer .unit)`. `concProgress` gives a Concurrent run `ob` with `QQ`; `specRun_block_offers` (induction, `q.length ≤ c < q.length + n`) gives `blocked`; `SameResults` gives an Async run `ob'` with the same summary; `asyncSeqSpec_proven` on `ob'` and `specRun_unbounded_offers` give `false`. Contradiction. `intMax` is never evaluated.
- Status: the theorem is the negation of the registered property, but `AGENTS.md` section 4 requires a bug record and a Scala reproducer for `refuted`. A reproducer needs about 2^31 list cells (immutable queue cells of about 24 bytes: about 48 GB; JVM compressed references stop at 32 GB; the project memory rule is 20 GB). So `refuted` is not allowed, and `proven` is impossible. **`open` is the correct status.** The registry note marks it "FALSE IN THE MODEL, not refuted" and gives the axiom set. Honest.
- The generic progress lemma (`MultiFiberProg.exists_obs_of_prog`): potential = (rank, bit), well-founded by `Prod.lex` (`rkLt_sub` into `lexWf`). A running state at full counters has bit 0, so its auto-yield must lower the rank (`GoodResR`: same rank only with `a ≤ cancelationCheckThreshold`, bit 2 → idle bit 1). A resume gives full counters (`cancelationCheckThreshold < autoCedeIters`, bit 0 < 1). The schedule uses `pick` only. `reach_halt` and `exists_obs_of_prog` read as correct. The auto-yield case in `QueueProg.goodResR_of_mStep` matches the model: `Model/Step.lean:1134-1141` yields when `autoCedeIters - 512 ≤ 0`, that is `a ≤ 512` (`show a ≤ 512; omega`), and `thr_lt : 512 < 1024` gives the full counters after a resume. The rank choices of `QueueProg` (start `(4, d, 0)`, join `(3, k, 0)`, child `(2, n, d)`, blocked/done `(1, 0, _)`, root after the join `(0, n, d)`) decrease along the one schedule of the header. This closes the progress gap of review 24 N3.
- No forbidden construct in any new Lean file (`grep`: no `sorry`, `admit`, `native_decide`, `bv_decide`, `ofReduceBool`, `axiom`, `implemented_by`, `extern`, `skipKernelTC`, `partial def`, `notation`).
- Wiring: `MultiFiberProg`, `QueueProgPos`, `QueueProg`, `QueueTwinSeq` are `HeavyProofs` roots (`lakefile.lean`) and in `heavyModules`. CI has not built them yet (run on `98d354c` cancelled; run on `277680e` queued; run on `0347a04` pending): C1.
- Real library: `spikes/queue-twin-seq` (README): 13995/13995 pairs agree under FIFO, `TestControl` (3 seeds) and the default runtime, v3.7.1 and series/3.x (copied, not re-run). 13995 = 1555 scripts × 9 (bounded and dropping pairs × 4 caps, plus the unbounded pair). This meets "test the statement against the real library first" for the reachable part.
- Answer: **open (correct status)**.

### Wrong-function test

- The statement did not change, so `wLifo_twin_breaks` still breaks it. **pass**.

Verdict entry 1: **FAITHFUL** (statement; status `open` correct).

## 2. Track N8: `std.Dispatcher.futureHoldsResult` (open)

### MIRROR

- **Variant 0 is unchanged.** The diff of `Std/Dispatcher.lean` adds `E.promW` (`effNs` tag 17), `DL.promBodyW` (tag 59), `DL.redeemW` (tag 60), their `toVal`/`ofVal?`/`ofFields`/`eIO`/`call` cases, and in `innerEff` a new branch `else if c.v == 34 || c.v == 35 then E.promW …`. For `v = 0` the action is still `E.prom st src res`. Tags 0–58 and 0–16 unchanged. `DL.promBody` (`promisory`, `DP:300-321`) was judged FAITHFUL in Phase 7.
- Harness (`Props/Phase8/DispatcherValue.lean`): the Phase 7 harness (`harnessed`, `prog`, cells 0, 2, 6) with a value task `taskV j = enter(j) *> ws[j].attempt.flatMap(r => record(j, r) *> IO.fromEither(r))` (namespace 163). So the task ends with the same value or error as `ws[j]`, and cell 2 holds `right x` or `left (err e)`. `VLam.call` has the right cases; `.vRet` returns `.prog (.pure v)` or `.prog (.error e)`. User code gets no handle.
- Citations at `v3.7.1`: `DP:62-66`, `:300-321`, `:411-470`, `:503`, `:615-621`, `IOS:1092-1102`. Correct.
- Inventory: 6 `modelled` rows (`unsafeToFutureCancelable`, `parallel#2`, `sequential#2`, `Worker.run`, `Executor.inplace`, `Executor.parallel`) list the new id; each is in the entry's `rows`. Answer: **yes**.

### PROPERTY

- Promise: `DP:62-66` ("a `Future` that holds the result of its evaluation"), and the twin `IO#unsafeToFutureCancelable` (`IOS:1092-1102`). Valid sources (a) and (c).
- Quantification: every `UserEnv`, map order `ho`, both kinds `par`, worker count `n`, worker choices `wc`, programs `ws`, fuel, `PChoice` list. Hypotheses `HypV`: `IsOrder ho`, `1 ≤ n`, well-formed programs (decision 27). No hypothesis assumes away the interesting case. Fixed: mode 0 (`unsafeToFutureCancelable`), no cancel, `await = true`. The cancel case and `await = false` are CE-0147 (`std.Dispatcher.canceledFutureFails`); the split is stated in the module header. Acceptable for a success companion.
- Conclusion only for tasks whose user program ended with `r` (cell 2). Tasks dropped before they start (CE-0091) and self-canceled tasks give no record, so the statement claims nothing for them. Correct for a value statement; see N4 for the wrong-function consequence. Answer: **yes**.

### SETTLED

- Open. Evidence: `futureValue_sat_seq` (R01, `sequential`, `[pure 7, raiseError e7]`, both promises hold the task result), `futureValue_sat_par` (R04, `parallel`, `sched 14 300`). The types read as exact. Smoke (registry note, raw note): v0 500 runs, 456 records, 0 violations; v34 456; v35 251 (after the fix of an ill-typed smoke program). Real library: 2000/2000 per kind (copied, not re-run).
- The proof plan ("a state invariant over `SchedP`") is the same open gap as the other Dispatcher entries. Answer: **open (correct status)**.

### Wrong-function test

- `futureValue_v34 : ¬ dispFutureValueV 34` and `futureValue_v35 : ¬ dispFutureValueV 35`: each instantiates the statement on the R01 input with `hypV_xv` and contradicts it with the kernel fact of R02 / R03. Correct negations of the variant statement. This answers review 32 N3 ("always fail").
- A variant that never completes the promise breaks the statement on the R01 input (the record exists, the promise would be `none`). A variant that never runs a task meets the statement vacuously (no record); that is covered by `std.Dispatcher.runsOnce` and the other Phase 7 entries, not by this row (N4). **pass**.

Verdict entry 2: **FAITHFUL** (statement).

## 3. Track N8: `std.Dequeue.zeroCapacityFifo` (refuted, CE-0148)

### MIRROR

- `Std/Dequeue.lean` and `Props/Phase7/Dequeue.lean` did not change. The track D mirror was judged FAITHFUL in review 20. The harness uses `newIO 0 t` (variant 0), `opProg o (.offer false (.nat i))` and `opProg o (.take false)` of the track D harness (`offer` = `offerBack`, `take` = `takeFront`), and `henv PQueue.natLe`.
- Code path at `v3.7.1` (checked line by line): `D:27` `trait Dequeue … extends Queue`; `D:71-73` `bounded`: `assertNonNegative`, so capacity 0 is allowed; `D:155-183` `_offer`; `D:163` `if size < capacity` (false for 0); `D:180` `offerers.enqueue(offerer)` (end of the queue), then `poll(offerer.get) *> poll(_offer(…))`; `D:208-212` `_take`, second case: take the element **and** release the next offerer, with no check. The twin `Queue.AbstractQueue._take` (`Q:437-446`) releases only `if (size - 1 < capacity)`. So the mechanism of the record is right. `Q:74-91`: `Queue.bounded(0)` is `synchronous`.
- Model risk: the track D difftest is small (30 fixed cases), but this refutation is confirmed on the real library (reproducer, 20/20 runs, three versions), and the model's k = 5 result `[0, 1, 3, 2, 4]` equals a real result (record; not a theorem, N3).
- Inventory: 5 rows list the new id and stay `todo`. Allowed by decision 28; the same as the CE-0121 rows (review 20 N2). Answer: **yes**.

### PROPERTY

- Source (a): a test that Cats Effect runs on the bounded `Queue` constructors (`QS:141`, `:155-167`, `boundedQueueTests` on `Queue.bounded` and `mapK`) and that `Dequeue` (a `Queue`) fails. `DequeueSuite.boundedDequeueTests` (`DequeueSuite.scala:73-154`) has three zero-capacity tests; none checks the order of waiting offerers ("offer/take with zero capacity" checks only the sum). Also `Q:31-33` (FIFO Scaladoc).
- `ZeroFifoT t` is a fair reading of the test: offerer `i` sleeps `i` then offers `i`; the root sleeps `2k` (the test: 10 ms for k = 5) and takes `k` times; the result must be `[0, …, k-1]`. It quantifies over every `k`, every fuel and every `PChoice` schedule, with no hypothesis. The model moves time only when no fiber can run, as `TestControl` does. The refuting `k` is 4, not the test's 5; the statement is for every `k`, so this is valid.
- Public API: `Dequeue.bounded[IO, A](0)`, `offer`, `take`. Reachable. The input is ordinary (the CE test itself), so the "exotic input" rule of section 6 does not apply.
- `PQueue.bounded(0)` left out: a `PQueue` promises priority order, not FIFO. Correct. Answer: **yes**.

### SETTLED

- `dqZeroFifo_refuted : ¬ dqZeroFifo` = `zero_breaks (.dq 0) 4 [] (by decide +kernel)`: the type is exactly the negation of the registered `prop` (`RegistryHeavy.lean`, `std.Dequeue.zeroCapacityFifo`). `zero_breaks` turns one run with a successful non-FIFO result into `¬ ZeroFifoT t` (fuel 3000, list `cs`, `outcomesP` witness `⟨3000, cs, hr⟩`). Sound by reading.
- No forbidden construct (`grep`). `DequeueZeroFifo` is a `HeavyProofs` root and in `heavyModules`. CI has not built it yet: C1.
- Bug record and reproducer: section 4. Answer: **yes** (by reading; C1 must confirm the build and the axioms).

### Wrong-function test

- Correct code meets the statement on the CE input: `qSync_run` and `qBounded0_run` (k = 5, `[0, 1, 2, 3, 4]`; `Queue.bounded(0)` is the same object as `synchronous`). So the statement is not one that no queue can meet. One schedule only; acceptable for a refuted row (the CE test also passes on `Queue` in Cats Effect's own CI).
- Limit: no fixed `Dequeue` variant (possible fix (b), the `size - 1 < capacity` check) was run, so the model does not show that this one check is the cause. The cause is clear from the source and the twin; N3. **pass**.

Verdict entry 3: **FAITHFUL** (refuted, CE-0148).

## 4. Bug records, reproducers, candidates

### CE-0148

- All required fields present (`id`, `title`, `priority` low, `kind` ordering, `area`, `files`, `functions`, `summary`, `likelihood`, `maybe_intended`, `reproducer`, `output` for v3.7.1, series/3.x, series/3.7.x, `expected`, `promised_by`, `cause`, `possible_fix`, `duplicates` with queries, `lean`).
- Reproducer `reproducers/CE-0148/Repro.scala`: pinned `cats-effect:3.7.1`; (A) `Dequeue.bounded(0)`, `TestControl.executeEmbed` 20 runs; (B) default runtime, 50 ms steps; (T) `Queue.bounded(0)` twin both ways; (P) PQueue as information only. The verdict needs (A) ≥ 1 non-FIFO run, (B) non-FIFO, and (T) always FIFO; the verdict line is the last statement of `main`. Recorded output: `REPRODUCED CE-0148` on all three versions (copied, not re-run). (B) is one run on the default runtime; a flaky (B) would give a false `NOT REPRODUCED`, not a false positive. Acceptable.
- `likelihood` low, `maybe_intended` "possible but unlikely", priority low: honest. For: PR #3194 treated the same reordering as a bug for `Queue` and added the test. Against: no Scaladoc sentence on the order of waiting offerers; `Queue.bounded(1)` and `Dequeue.bounded(1)` reorder too (Z1b) with no test. No element is lost. Not inflated.
- `cause` and `possible_fix` match the source (`D:208-212`, `:163`, `:180`; fix (b) is the check of `Q:441`). `lean.ordinary_inputs` says "with 3 or fewer waiting offerers the default schedule keeps the order": this is one run (`dqZero3_run`, k = 3, one schedule), not a claim over schedules (N3).
- Duplicates: the record lists 24 issue queries with 0 results, the titles of the "Dequeue"/"PQueue"/"fifo order" results, and PR searches (PR #3194, #3606 related). I did not repeat them. The list is complete enough for section 6.

### CE-0147 updates (review 32 N1, N2)

- N2: scenario (D) (`sequential(await = true)`, first effect sleeps 300 ms, second effect submitted and canceled before start). This is the `Unstarted` path: `DP:343-349` sets `CancelRequested(latch)` and returns `latch.future`; the worker completes the latch and skips the task (`DP:453-454`). The recorded output `first = 1, cancel = (), result = PENDING, ran = false` fits the code. The verdict now needs (D). The wording "removes the task" is corrected to "sets the state to `CancelRequested` … the worker skips". `lean.unstarted_path` says that R29 covers only the Running path. Correct and honest.
- N1 (handled in decision 97): the #2448 wording now says "opened by a user". Not changed in this diff.

### N4 candidate (finalizer throws vs raises)

- Probe G (raw note): G1 throw → `Left(E2)`, nothing reported; G2 raise → `Left(E1)`, E2 reported. The cause matches `IOS:523-530`: `case e => finalizer(Outcome.errored(e)).reportError` (`:527`); a throw in `finalizer(…)` happens before `.reportError` exists, inside the `handleErrorWith` function of `onError` (`IOS:605-606`), so the run loop makes E2 the new error. G3/G4 run the kernel default (`kernel/…/MonadCancel.scala:365-372`, `handleError(fin(…))(_ => ())`): a raised E2 is swallowed, not reported. The correction of track N7's "F2k" is right (`IOS:2026-2027`: `asyncForIO.guaranteeCase` forwards to `IO#guaranteeCase`).
- "Candidate, not filed" is justified: a bug record needs a Lean refutation (section 4), and the model has no variant for a finalizer function that throws versus one that returns `raiseError`; the record gives the next step (variant, statement, reproducer from G1/G2), priority low and `maybe_intended` possible. The precedent is now track N row N3 (`40a7dde791`, `4764d05e48`), as review 32 N4 asked. This closes review 32 N4.

## 5. Review 32 conditions and CI (state at 2026-12-16 06:30 UTC)

| Run | Workflow | Commit | State |
|---|---|---|---|
| `49715771495` | CI | `3ad2cc1` | success (204 jobs; "Lean build and proof checks", "Difftest runner (Scala)", "Heavy proofs audit (roots, audit_heavy, axioms)" success) |
| `49726401622` | Paranoid kernel check | `277680e` | success ("Independent kernels") |
| `49726404850` | Paranoid kernel check (heavy proofs), sharded | `277680e` | in progress (build jobs success; "Heavy proofs audit and shard export" in progress) |
| `49726387505` | CI | `277680e` | queued |
| `49723907940` | CI | `98d354c` (Q8) | cancelled |
| `49734398690` | CI | `0347a04` | pending |

- **C1 (review 32): met.** Run `49715771495` on `3ad2cc1` is green, with the difftest self-test and the heavy audit of `DispatcherFuture`, `QueueFamL`, `QueueAsyncFam`, `QueueAsyncSpec`. The cause of the `8d93d3d` Difftest failure is recorded in decision 97 (sbt server socket race before `flock`).
- **C2 (review 32): half met.** `paranoid.yml` is green on `277680e` (contains `3ad2cc1`). The sharded `paranoid-heavy.yml` on `277680e` is still running. Replaced by the new C2 (`0347a04` contains `277680e`).
- `277680e` contains track Q8 (`98d354c`) but not the track N8 commits (`321f0ac`, `0addcfe`, `8c7c932`). So no CI run has built `DispatcherValue` or `DequeueZeroFifo` yet, and no green CI run has built the Q8 heavy modules yet.

## 6. Gate judgment

**Batch 8.13: PASS on conditions C1, C2.** No blocker. Track Q8 proved progress for every queue kind with a sound ranked lemma (auto-yield case checked against `IOFiber` and the model) and showed that `std.Queue.twinSeq` is false in the model because of a real difference in `Queue.scala`; the row correctly stays `open`, because a reproducer is out of reach. Track N8 added a success companion of CE-0147 with kernel wrong functions (variant 0 unchanged), found CE-0148 (`Dequeue.bounded(0)` fails a test that Cats Effect runs on `Queue.bounded(0)`), completed CE-0147 with the `Unstarted` path on the real library, and recorded the throw-vs-raise candidate with a valid reason. All verdicts depend on C1 for the build and the axiom check.

## Blockers

None.

## Conditions

- **C1** (batch 8.13 gate; replaces review 32 C1): CI green on `0347a04` (run `49734398690`) or on a later commit that contains it (a run cancelled by a newer push does not count; any later green commit does): "Lean build and proof checks" (`Props/Phase8/DispatcherValue`, `Props/Phase8/DequeueZeroFifo`, `Proofs/Phase8/DispatcherValueCommon`), "Difftest runner (Scala)" (self-test within its 60 s bound), "Heavy proofs audit" (`DispatcherValue` with `DispatcherValueRuns/R01`–`R04`, `DequeueZeroFifo`, `MultiFiberProg`, `QueueProgPos`, `QueueProg`, `QueueTwinSeq`; the printed axioms of `dqZeroFifo_refuted`, `twinSeq_false_model`, `concProgress`, `asyncProgress`, `futureValue_sat_seq`, `futureValue_sat_par`, `futureValue_v34`, `futureValue_v35` are a subset of `propext`, `Classical.choice`, `Quot.sound`), inventory and wiki checks. If a heavy module fails, the verdict of its row is HOLLOW (not settled) until fixed.
- **C2** (replaces review 32 C2): one `paranoid.yml` run and one sharded `paranoid-heavy.yml` run on a commit that contains `0347a04`; record each kernel × shard result in `raw/`. QUESTIONS.md Q7 (three kernel × declaration pairs that do not finish on a hosted runner: nanoda on the ACSeq shard, con-ron on `MapRefWitness`, leanchecker-paranoid on the `MutexSeqSpec` shard) **does not block this gate**, because no batch 8.13 module is in those pairs and the user's default in Q7 keeps the jobs in the matrix. Conditions on that: (a) the red jobs are exactly those known pairs, each recorded with its log line; (b) each new batch 8.13 heavy module is checked green by all six kernels; if a new module is in the same shard as `MutexSeqSpec` and leanchecker-paranoid fails there, rerun, or record that kernel result for the new module as missing and keep this condition open. Any other red kernel job, or a kernel that rejects a constant, is a blocker. A coverage-check failure or a timeout outside Q7: record it with the log line; fix the tool, not the check.

## Notes

- N1 (medium): `std.Queue.twinSeq` is false only for scripts with more than `intMax` offers, and it can never be settled under the project rules. `AGENTS.md` section 6 asks to "also state and settle the property for ordinary inputs". Register a variant now (for example `std.Queue.twinSeq.short`: the same statement for scripts with at most `intMax` offers, or for every pair except the unbounded one plus the unbounded pair on scripts shorter than `intMax`), `open`, with the spike as smoke and `wLifo` as wrong function. Its proof needs the out lemma that track Q8 named (`H.out = enc es` in the Q6 core invariants). Give it to the next Q track.
- N2 (low): the registry note of `twinSeq` says "the same difference is in the Scala code". Add the reach: the Concurrent side is `private[effect]` (`Q:101-103`) and is reached through the public API only by `Queue.unbounded[F]` with an `F` that is not `Async` (`Q:160-167`); for `IO`, `Queue.unbounded` is always `UnboundedAsyncQueue`. The difference also contradicts the Scaladoc of `unbounded` ("offer never blocks semantically") for such an `F` (review 25 N2 said this; the new note does not).
- N3 (low): CE-0148. (1) The Lean refutation uses k = 4; the reproducer uses k = 5 only; the model result for k = 5 (`[0, 1, 3, 2, 4]`) is claimed but is not a theorem. Add k = 4 to the reproducer, or add a kernel run for k = 5. (2) `lean.ordinary_inputs` generalizes from one run (`dqZero3_run`, k = 3, one schedule); write "with k = 3 the default schedule keeps the order (one run)". (3) A fixed `Dequeue` variant with the `size - 1 < capacity` check of `Q:441` would show in the model that this check is the cause; optional.
- N4 (low): `std.Dispatcher.futureHoldsResult` claims nothing for tasks that never record a result. So a Dispatcher that never runs a task meets it. This is acceptable for a value statement, because `std.Dispatcher.runsOnce` and the other Phase 7 entries cover execution; say so in the registry note ("execution is the subject of other entries").
- N5 (info): 5 Dequeue rows stay `todo` although the refuted CE-0148 entry names them. Decision 28 allows `modelled` now; `todo` is the same choice as for CE-0121 (review 20 N2). No change needed; a future inventory pass can move the rows of refuted Dequeue entries together.
- N6 (info): `wiki/log.md` entries of tracks Q8, K2, K2 review and N8 keep one blank line between entries (review 32 N5 respected).
- N7: confidence 0.85. Facts come from reading code, diffs, `gh` output and the Scala source, not from a build. No CI run has built the N8 heavy modules, and no green run has built the Q8 heavy modules. Reproducer outputs, smoke counts and spike results are copied from the records, not verified.

## Metrics

- This batch: 3 rows judged: 3 FAITHFUL (1 refuted: `std.Dequeue.zeroCapacityFifo`; 2 open: `std.Dispatcher.futureHoldsResult`, `std.Queue.twinSeq`).
- Phase 8 (reviews 21–33): 36 distinct rows judged: 36 FAITHFUL (6 proven, 15 refuted, 15 open), 0 HOLLOW (review 32 count plus 2 new rows; `std.Queue.twinSeq` was judged before and stays open).
- Registry (all phases): 129 entries; 9 proven, 27 refuted, 93 open (recounted).
- Inventory: no row `todo` → `modelled`; 11 rows list a new entry (6 `modelled` Dispatcher rows, 5 `todo` Dequeue rows).
- Bug records: CE-0148 new (CE-0149, CE-0150..CE-0164 unused).
- Real library (copied): `spikes/queue-twin-seq` 13995/13995 (FIFO, `TestControl`, default runtime; v3.7.1, series/3.x); CE-0148 20/20 `TestControl` runs not FIFO, twin 0/20; futureHoldsResult probe 2000/2000 per kind.
