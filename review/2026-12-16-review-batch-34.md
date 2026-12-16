# Review batch 34 (2026-12-16): Phase 8 batch 8.14 gate (tracks Q9 and N9)

Reviewer: independent agent. It did not write the code. It read the diff `2a023c0..dfeefc7`: `Registry.lean`, `RegistryHeavy.lean`, `lakefile.lean`, `Props/Phase7/Queue.lean` (diff, `Op`, `specRun`, `SeqSpec`, `twinPairs`, `SameResults`, `twinSeq`, `events`, `ev`), `P8/QueueTwinSeqOrdinary.lean`, `P8/QueueSpecSteps.lean` (diff), the diffs of `P8/QueueConcCore.lean`, `QueueConcChild.lean`, `QueueConcSpec.lean`, `QueueAsyncSpec.lean`, `QueueProgPos.lean`, `QueueProg.lean`, `Props/Phase8/HotswapSwapOwn.lean`, `P8/HotswapSwapOwn.lean`, `P8/HotswapSwapOwnCommon.lean`, `P8/HotswapSwapOwnRuns/R_own_ref.lean` (structure), `Std/Hotswap.lean` (`swapIO`, `hswapIO`, `HL.thenGet`; not changed), `Std/DequeueFixedZero.lean`, `Std/Dequeue.lean:665-700` (`takeMod`, `tryTakeMod`), `P8/DequeueZeroFifoFixed.lean`, `tools/HsRuns/Dump.lean` (diff), `tools/HsRuns/gen_n9.py`, `bugs/CE-0148.yaml` (diff), `bugs/CE-0149.yaml`, `reproducers/CE-0148/Repro.scala`, `reproducers/CE-0149/Repro.scala`, `inventory/inventory.csv` (diff), the raw notes of tracks Q9 and N9, the wiki changes, and the Scala source at `v3.7.1` and `v3.6.4` (`git -C ~/Projects/cats-effect show <tag>:<path>`; HEAD of that checkout not changed). It did not run a build, Lean, a test, sbt, scala-cli or the difftest. Read-only commands only: `git log`/`git diff`/`git show`/`git fetch`, `grep`, a Python CSV diff of the inventory; `gh run list` on this repository.
Reviewed commit: `dfeefc7`. Range: `2a023c0..dfeefc7` (track Q9 `b36ecd4`, `ba40aa5`; track N9 `8a2d0c7`; merge `dfeefc7`).
Rubric: `AGENTS.md` sections 5 and 6 (MIRROR, PROPERTY, SETTLED, wrong-function test; when unsure, the answer is no); decisions 27, 28, 53, 55, 58, 99, 100; review batch 33 (conditions C1–C2, notes N1, N3).
Abbreviations: `Q` = `std/shared/src/main/scala/cats/effect/std/Queue.scala`, `D` = `std/shared/src/main/scala/cats/effect/std/Dequeue.scala`, `HS` = `std/shared/src/main/scala/cats/effect/std/Hotswap.scala`, `NH` = `std/shared/src/main/scala/cats/effect/std/NonEmptyHotswap.scala`, `P8` = `CatsEffectInLean/Proofs/Phase8/`.

## Summary

| # | Entry | Status | MIRROR | PROPERTY | SETTLED | Wrong function | Verdict |
|---|---|---|---|---|---|---|---|
| 1 | `std.Queue.twinSeq.ordinary` (new) | proven | yes (the Q6/Q7 mirrors; `twinSeq` harness unchanged) | yes (bound exact and from `Q:101-106`, `:405`, `:422`; other quantifiers kept; N1) | yes by reading (type exact; CI pending: C1) | a side that drops or changes one trace value breaks it; "always block" is excluded by the seqSpec rows | **FAITHFUL** |
| 1a | `std.Queue.Concurrent.seqSpec`, `std.Queue.Async.seqSpec` (changed proofs) | proven | unchanged | unchanged (theorem types unchanged) | yes by reading (CI pending: C1) | unchanged | **FAITHFUL** (stays) |
| 2 | `std.Hotswap.swapReturnsOwn` (new) | refuted (CE-0149) | yes (track H mirror unchanged; `hswapIO` = `HS:109-113`) | yes (`HS:57-58`; twin v3.6.4 `HS:131-139`; hypotheses are test shapes) | yes by reading (two kernel runs; record; reproducer; CI pending: C1) | v7 breaks it; FIFO witness meets it; no fixed twin (N3); same-index weakness documented (N4) | **FAITHFUL** |
| 3 | `std.Dequeue.zeroCapacityFifo` (CE-0148 update) | refuted | yes (variant 71 adds only the `Q:441` check) | unchanged | yes (k = 4 now in the reproducer) | variant 71 keeps the order on k = 4, 5 (kernel) | **FAITHFUL** (stays) |

This batch: 2 new rows judged: 2 FAITHFUL (1 proven, 1 refuted). 3 earlier rows re-checked after changes: all stay FAITHFUL.
Audit (recounted from both registries, `status :=`): **131 entries, 10 proven, 28 refuted, 93 open** (`Registry.lean` 111: 2/21/88; `RegistryHeavy.lean` 20: 8/7/5). Matches the expected count (review 33: 129/9/27/93; +1 proven `std.Queue.twinSeq.ordinary`; +1 refuted `std.Hotswap.swapReturnsOwn`).
Inventory: 3255 rows (1863 excluded, 1305 todo, 87 modelled), no status change. 28 rows got a new entry id in their last column (22 Queue rows: 17 `todo`, 5 `modelled`; 6 Hotswap rows `modelled`).
New bug record: CE-0149. Blockers: none. Gate batch 8.14: **PASS on conditions C1, C2** (section 6).

---

## 1. Track Q9: `std.Queue.twinSeq.ordinary` (proven)

### MIRROR

- The property uses the `twinSeq` harness (`runs`, `SameResults`, `twinPairs`) of `Props/Phase7/Queue.lean`. No existing definition changed: the diff of that file only adds `Op.adds` and `twinSeqOrdinary`. The Q6/Q7 mirrors (`Std/QueueConcurrent*`, `Std/QueueAsync*`, `Std/QueueFactory`) did not change.
- The proof uses `concQQ` and `asyncQQ`: these are the old bodies of `concSeqSpec_proven` and `asyncSeqSpec_proven` with `QQ` as the result. They run the real child chains and root chains of tracks Q6/Q7. `concProgress` and `asyncProgress` are from track Q8 (review 33: sound).
- Citations at `v3.7.1` checked: `Q:101-103` (`unboundedForConcurrent = boundedForConcurrent(Int.MaxValue)`), `Q:105-106` (`UnboundedAsyncQueue`), `Q:405` (`offer`: `if size < capacity`), `Q:422` (`tryOffer`: `if size < capacity`). `QueueFactory.intMax = 2147483647` = `Int.MaxValue`. Answer: **yes**.

### PROPERTY

- Statement: `∀ cap, 2 ≤ cap → cap < asyncLimit → ∀ p ∈ twinPairs cap, ∀ s, s.countP Op.adds ≤ intMax → SameResults p.1 p.2 s ∧ SameResults p.2 p.1 s`. All quantifiers of `twinSeq` stay: every cap in the range, all three pairs, every script, both directions, every schedule (inside `runs`). The one new hypothesis is the bound on adds.
- The bound is exact for its purpose. `Op` has six cases; only `offer` and `tryOffer` add an element. In a `BoundedQueue` both add only if `size < capacity` (`Q:405`, `:422`). The size before an add is at most the number of earlier adds. So with at most `intMax` adds no add meets the capacity `Int.MaxValue`. `intMax + 1` offers is the input of `twinSeq_false_model`. `tryOffer` counts, correctly: on a full `block intMax` queue it returns `false`, on `unbounded` it returns `true`.
- The hypothesis does not assume away an interesting case. It removes only scripts with more than 2^31 − 1 adds, where the real difference of `Q:101-106` lives (review 33: no reproducer can reach it; the row `std.Queue.twinSeq` keeps it, `open`). `AGENTS.md` section 6 asks for exactly this ordinary-input row. Review 33 N1 is closed.
- Limit (N1): the bound applies to all three pairs, but the proof uses it only for the unbounded pair (`specRun_block_eq_unbounded`). The bounded and dropping pairs get `he` by `rfl` with no bound. So the model gives more than the row states: the bounded and dropping twins agree on every script. No registered row says this now. Not a blocker. Answer: **yes**.

### SETTLED

- `twinSeqOrdinary_proven : twinSeqOrdinary`: the type is exactly the registered `prop`. The proof reads as sound: `same_of_qq` gets equal summaries from `QQ` and equal traces from `evs_inj`, with the side condition "no tag 8" from `specRun_tag_lt` (all spec tags < 8: tags 0–7, `blockEvs` gives 6).
- `evs` (`QueueSpecSteps`): `out.reverse.map decEv`; `decEv` maps an event value `(t, i, x)` to itself and every other value to `(8, 0, v)`. So `evs` keeps every value and is injective where no tag is 8 (`decEv_inj`, `map_decEv_inj`, `evs_inj`). `events_of_evs` shows that `evs out = es` with no tag 8 gives `events out = es` (`filterMap_of_decEv`). This is a strict strengthening of the old bookkeeping: each invariant now fixes the whole trace, not only its event values. Every `out` write in the core goes through `evs_cons_ev` or `evs_drainedOut`, which have the same shape as the old lemmas. If one write were not an event value, the strengthened invariant would not hold, and the build would fail. So C1 checks this.
- `specRun_block_eq_unbounded` (induction over the script with `q.length + adds ≤ c`): each of the six op cases is handled; `offer`/`tryOffer` use `q.length < c`; `take`/`tryTake` lower `q.length` and keep the bound. Correct.
- Theorem types of the proven rows: `concSeqSpec_proven : concSeqSpec` and `asyncSeqSpec_proven : asyncSeqSpec` are unchanged (`fun k s hk ob hrun => qq_seq (concQQ …)`). `concSeqSpec`, `asyncSeqSpec`, `SeqSpec` did not change. Rows `std.Queue.Concurrent.seqSpec` and `std.Queue.Async.seqSpec` stay **FAITHFUL** (review 31, 32), subject to C1.
- Q8 modules `QueueProgPos`, `QueueProg`: only `events` → `evs` in hypotheses and constructors (`RunR.cblk`, `IdleR.blk`, `IdleR.done`, `cseg_endR`, `cnormR`, `pnormR`). `exists_run_of_child` keeps its role. Correct by reading.
- No forbidden construct in any changed or new Lean file (`grep`: no `sorry`, `admit`, `native_decide`, `bv_decide`, `ofReduceBool`, `axiom`, `implemented_by`, `extern`, `skipKernelTC`, `partial def`, `notation`).
- Wiring: `QueueTwinSeqOrdinary` is a `HeavyProofs` root and in `heavyModules`. The track ran `scripts/check_heavy_module.sh` on 8 modules (exit 0, 709 constants; copied, not re-run). CI has not built it yet: C1.
- Real library (copied, not re-run): 41355/41355 pairs agree under FIFO, `TestControl` (3 seeds) and the default runtime, v3.7.1 and series/3.x. The re-run of a differing pair with a 5 s timeout is a fair fix for a timeout artefact (the shorter trace was a prefix, and FIFO and `TestControl` agreed). Answer: **yes** (by reading; C1).

### Wrong-function test

- `SameResults` asks for an equal summary and an equal `out`. A side that drops, adds or changes one trace value, or that gives another summary, breaks the statement on the first script where it differs. A side that permutes elements breaks it (the trace holds the taken values).
- A pair where both sides always block meets `SameResults`. That model would fail `concSeqSpec_proven`/`asyncSeqSpec_proven` (each run meets `specRun`), so the project excludes it. The track notes say this. **pass**.

Verdict entry 1: **FAITHFUL** (proven).

## 2. Track N9: `std.Hotswap.swapReturnsOwn` (refuted, CE-0149)

### MIRROR

- `Std/Hotswap.lean` did not change in this range. Track H judged it FAITHFUL (review 19). `hswapIO s st next v = .flatMap (swapIO s st (someRes next) v) (HL.thenGet s st v).fn`, and `HL.thenGet` runs `getOptUseIO … HL.optGet`. That is `nes.swap(next.map(_.some)) *> get.use(_.get.pure[F])` (`HS:112`, `get = nes.getOpt` `HS:115`): two lock sections, as in the source. `swapIO` mirrors `NH:121-129` (`poll(next.allocated)`, `exclusive.mapK(poll).onCancel(Resource.eval(fin)).surround(swapFinalizer(…))`); `clear` = `swap(Resource.pure(none))` (`NH:180`).
- Citations checked at `v3.7.1`: `HS:53` (`@deprecated`), `HS:57-58` (Scaladoc), `HS:97-99` (`apply`), `HS:105-119` (`create`), `HS:109-113` (`swap`), `NH:121-129`, `NH:172-178` (`getOpt`), `NH:180` (`clear`). At `v3.6.4`: `HS:131-139` (`swap` under one exclusive section, `swapFinalizer(Acquired(r, fin)).as(r)` at `:136`). All correct.
- Inventory: 6 Hotswap rows (`create`, `apply`, `swap`, `clear`, `NonEmptyHotswap.swap`, `NonEmptyHotswap.empty`) are `modelled` and list the new id; each is on the code path of the statement. Answer: **yes**.

### PROPERTY

- Promise: the Scaladoc of `swap` (`HS:57-58`: "returns the newly allocated `R`"), and the twin (the same public method at v3.6.4, which returned its own `r`). The class is deprecated since 3.7.0 but still public and still documented with the same sentence. Sources (a) and (c).
- Statement `hsSwapOwnV 0`: for every `UserEnv`, kind 2 (`create`) or 3 (`apply`), every script list `fs` of `swap j`, `get`, `getOpt`, `clear`, every fuel and every `PChoice` schedule: a stopped run is `Succeeded(())`, and the `n`-th result of fiber `t` for a `swap j` is `Right(i)` where instance `i` belongs to resource `j`.
- Hypotheses:
  - Pure user programs (acquire, release, lease body). The race needs none of them to raise. With a raising acquire, the documented result is a `Left`, so the conclusion would be wrong for correct code. Valid exclusion.
  - No cancels. A canceled fiber logs no result for its last op, so the conclusion needs this. The race does not need a cancel. Valid.
  - No late ops (CE-0100 territory, statement 4). Valid.
  - None of these removes the interesting case: two overlapping `swap`s, or `swap` and `clear`, on the default schedule shapes.
- The conclusion "a stopped run is `Succeeded(())`" is met by correct code with pure programs (no deadlock without late ops: track H statements). Answer: **yes**.

### SETTLED

- `hsSwapOwn_refuted : ¬ hsSwapOwn` = `result_break (v := 0) (Or.inl rfl) own_ref_halt 0 0 1 …`: `hsSwapOwn` is `hsSwapOwnV 0`, so the type is exactly the negation of the registered `prop`. `result_break` instantiates the statement with `u`, `P3`, `allWF_P3`, `pure_P3`, fuel 900, `schOf (some 109)`, and contradicts it with fiber 0's result `Right(1)` and instance 1 = `pair (nat 2) (nat 1)` (resource 2, not 1). Sound by reading. `hsSwapOwn_refuted_clear` gives the same negation from `own_clr` (the result is a `Left`).
- Schedule: `pick 0` × 109, then one `preempt`, then FIFO. This is an allowed `PChoice` list; no extra power. `runP_fifo_prefix` (induction on `k`, halted case through `runP_halted`) and `runOwn_pre` make the chunked proof equal to the run of the statement. Correct by reading.
- Kernel runs: each chunk is `decide +kernel` (no `native_decide`); `eq_fin` composes the chunks with `runP_add`. The generator (`gen_n9.py`, `Dump.lean` `own_*`, `preOf`) is untrusted tooling: the kernel checks every literal state. `Dump.lean` takes the `preempt` when `n = k` before the tick, which is index `k` of `replicate k (pick 0) ++ [preempt]`; it forces chunk ends at `k` and `k + 1`, as `runOwn_pre` needs. Consistent.
- Wiring: `HotswapSwapOwn` is a `HeavyProofs` root and in `heavyModules`; the four run modules are imported by it. CI has not built them: C1. The note says about 6 GB per chunk build; C1 must show that the heavy job finishes.
- Real library (copied, not re-run): `reproducers/CE-0149/Repro.scala` runs `Hotswap.create[IO, Int]` with two `parTupled` swaps (A) and a swap with a `clear` (B), 200 rounds each, on the default runtime. The verdict line is the last statement of `main`. Outputs: v3.7.1 181/200 and 93/200, series/3.x 134/200 and 98/200, series/3.7.x 181/200 and 89/200, v3.6.4 0/200 and 0/200. The v3.6.4 run is a strong twin check: the same program, the same runtime, no race.
- Answer: **yes** (by reading; C1).

### Wrong-function test

- `swapOwn_v7 : ¬ hsSwapOwnV 7`: variant 7 (`swap` drops the new resource) breaks the statement on the FIFO run (`NoSuchElementException` results). `swapOwn_sat`: v3.7.1 on the FIFO schedule meets the conclusion on that input. So the statement is not one that every function breaks or every function meets.
- Limit (N4): the conclusion names the resource index `j`, not the fiber that allocated the instance. A variant that gives two swaps of the same `j` each other's instance meets it. The Props header says this; the refuting inputs use distinct `j`. For a refuted row this only makes the statement weaker, so the refutation stays valid.
- Limit (N3): no fixed twin (the v3.6.4 `swap` under one lock section) is run on the refuting schedule. The cause is clear from the source and the v3.6.4 reproducer run. **pass**.

Verdict entry 2: **FAITHFUL** (refuted, CE-0149).

## 3. CE-0148 updates (review 33 N3)

- Reproducer: k = 4 and k = 5 are both in the REPRODUCED condition (for each k: (A) `TestControl` ≥ 1 of 20 runs not FIFO, (B) default runtime ≥ 1 of 20 runs not FIFO, twin (T) `Queue.bounded(0)` 0 of 20 on both runtimes). k = 2 and k = 3 are information only. The verdict line is the last statement of `main`. The recorded outputs (copied) fit: v3.7.1 k = 4 16/20 and 19/20; series/3.x 17/20 and 17/20. N3 (1) closed.
- `ordinary_inputs` now gives the table over k = 2..5, both versions, 20 runs per cell, and says that the model's k = 3 default run keeps the order while other real interleavings break it, and that no model schedule for k = 3 was searched. Honest. `likelihood` now says "three or more offerers". N3 (2) closed.
- Variant 71 (`Std/DequeueFixedZero.lean`): `fixedTakeMod` differs from variant-0 `takeMod` (`Std/Dequeue.lean:670-687`) only in the case "queue non-empty, an offerer waits" (`D:208-212`). There it adds `if st.size - 1 < cap` (the check of `Q:441`): if true, it calls the variant-0 closure (take and release, as `Q:442-443`); if false, it writes `queue := rest, size := size - 1` and keeps the offerers, with `dPure a` (as `Q:445`). Every other case calls the variant-0 closure. `size ≥ 1` when the queue is non-empty, so the `Nat` subtraction equals the `Int` one. `fixEnv` swaps only `takeMod` of objects with variant 71; `71` collides with no battery code (`≤ 64`), `vFixed = 50`, `vFixedTakeN = 70`. `Std/Dequeue.lean` did not change. This is the fix and nothing else. `tryTakeMod` is not changed, which is correct: `Q`'s own `tryTake` (`Q:484-496`) has no such check either.
- `fixed4_run`, `fixed5_run`: `decide +kernel` on `goodB k (runZF k [])`, the same harness and fuel as `dqZeroFifo_refuted`. The module header says this is evidence for the cause, not a proof of `ZeroFifoT` for the fixed twin. Correct. N3 (3) closed.
- Registry note of `std.Dequeue.zeroCapacityFifo` updated; the statement and theorem did not change. Verdict stays **FAITHFUL**.

## 4. Track N9 search rows

| Row | Outcome | Judgment |
|---|---|---|
| H1, H2, H3 | CE-0149 | filed with a Lean refutation and a reproducer: correct |
| M1–M4 | `MutexSuite` tests on `Mutex` and on the twin `Semaphore(1).permit`: both pass (TestControl 50/50; default runtime 3 × 200–300 rounds) | "not stated" is justified: no disagreement, and Mutex/Semaphore rows exist (track S, P2) |
| B | `CyclicBarrier` race 1, `AtomicCell` twins, read only | "not filed" is justified: race 1 is the known "cancel after the action finished" shape in `latch-barrier-model.md`; the epoch check of `CyclicBarrierSuite.scala:80-100` is in the model; no difference found in `AtomicCell` |
| F | finalizer throw vs raise (track N8 N4) | "not settled" is justified for this track: a fixed twin needs `Model/Bracket.lean`, which most heavy batteries import. It is now carried for the second time (N5) |

Duplicate searches of CE-0149: 8 issue queries with 0 results, the titles of the "Hotswap" results, PR searches, and the PR #4267 review comments read. I did not repeat them. Complete enough for section 6.

### CE-0149 record

- All required fields present. `priority` low, `likelihood` "low to medium for users of the old API", `maybe_intended` "possible": honest. The code comment (`HS:110-111`, "leaks the contents of the Resource … intentionally") and the PR #4267 review are quoted, and the record separates the accepted leak (the `R` used outside the lock, true in 3.6 too) from the new behaviour (a wrong `R`, a raise from a successful swap). The class is deprecated; the record says so in `files` and `likelihood`. Not inflated.
- `possible_fix` (N2): the sketch `F.uncancelable(poll => poll(next.allocated).flatMap { case (r, fin) => nes.swap(Resource.make(F.pure(r.some))(_ => fin)).as(r) })` is not verified, and its cancel sentence is not right. `nes.swap` has its own `F.uncancelable` (`NH:122`); its `poll` only undoes that inner mask, so under the outer `uncancelable` the lock wait (`exclusive.mapK(poll)`, `NH:125`) is not cancelable at all. In v3.6.4 the lock wait was cancelable. The sketch removes no resource, but it turns a cancelable wait into one that cannot be canceled. A sketch that keeps the cancel behaviour: put the allocated value in a cell during the allocation, for example `F.ref(Option.empty[R]).flatMap(cell => nes.swap(next.evalTap(r => cell.set(r.some)).map(_.some)) *> cell.get.map(_.get))`. Also unverified; mark either one "not verified".

## 5. Review 33 conditions and CI (state at 2026-12-16, `gh run list`)

| Run | Workflow | Commit | State |
|---|---|---|---|
| `49752443708` | CI | `dfeefc7` | pending |
| `49748151415` | CI | `ba40aa5` | cancelled |
| `49737030401` | CI | `2a023c0` | cancelled |
| `49734398690` | CI | `0347a04` | cancelled |
| `49726404850` | Paranoid kernel check (heavy proofs), sharded | `277680e` | in progress |
| `49726401622` | Paranoid kernel check | `277680e` | success |
| `49726387505` | CI | `277680e` | in progress |

- **Review 33 C1: not met yet.** No CI run on `0347a04` or a later commit finished (the runs on `0347a04`, `2a023c0`, `ba40aa5` were cancelled by newer pushes). `dfeefc7` contains `0347a04`, so a green run on `dfeefc7` closes review 33 C1 and this batch's C1 together.
- **Review 33 C2: not met yet.** No paranoid run on a commit that contains `0347a04`.
- So the Q8, N8 and the new Q9, N9 heavy modules are not yet built by CI. All proof verdicts of this batch depend on C1.

## 6. Gate judgment

**Batch 8.14: PASS on conditions C1, C2.** No blocker. Track Q9 closed review 33 N1 with a proven ordinary-input row whose only new hypothesis is the exact `Int.MaxValue` bound, through a small and sound strengthening of the Q6/Q7 bookkeeping that keeps the types of both proven seqSpec rows. Track N9 closed review 33 N3 (k = 4 reproducer, corrected `ordinary_inputs`, fixed twin variant 71 that adds only the missing check) and found CE-0149, a real 3.7.0 regression of a public (deprecated) method, refuted in Lean with a schedule that the real library shows on the default runtime and not on v3.6.4.

## Blockers

None.

## Conditions

- **C1** (batch 8.14 gate; replaces review 33 C1): CI green on `dfeefc7` (run `49752443708`) or on a later commit that contains it (a run cancelled by a newer push does not count): "Lean build and proof checks" (`Props/Phase7/Queue` with `twinSeqOrdinary`, `Props/Phase8/HotswapSwapOwn`, `Std/DequeueFixedZero`), "Difftest runner (Scala)", inventory and wiki checks, and "Heavy proofs audit" with: `QueueTwinSeqOrdinary`; the changed `QueueConcCore`, `QueueConcChild`, `QueueConcSpec`, `QueueAsyncSpec`, `QueueProgPos`, `QueueProg`, `QueueTwinSeq`; `HotswapSwapOwn` with `HotswapSwapOwnCommon` and `HotswapSwapOwnRuns/R_own_ref`, `R_own_clr`, `R_own_w`, `R_own_v7`; `DequeueZeroFifoFixed`; and the review 33 modules (`DispatcherValue` with R01–R04, `DequeueZeroFifo`, `MultiFiberProg`). The printed axioms of `twinSeqOrdinary_proven`, `concSeqSpec_proven`, `asyncSeqSpec_proven`, `twinSeq_false_model`, `hsSwapOwn_refuted`, `hsSwapOwn_refuted_clear`, `swapOwn_sat`, `swapOwn_v7`, `fixed4_run`, `fixed5_run`, `dqZeroFifo_refuted`, `futureValue_sat_seq`, `futureValue_sat_par`, `futureValue_v34`, `futureValue_v35` are a subset of `propext`, `Classical.choice`, `Quot.sound`. If a heavy module fails or the heavy job runs out of memory or time, the verdict of its row is HOLLOW (not settled) until fixed; do not drop a module from the audit to get green.
- **C2** (replaces review 33 C2): one `paranoid.yml` run and one sharded `paranoid-heavy.yml` run on a commit that contains `dfeefc7`; record each kernel × shard result in `raw/`. QUESTIONS.md Q7 (nanoda on the ACSeq shard, con-ron on `MapRefWitness`, leanchecker-paranoid on the `MutexSeqSpec` shard) **does not block this gate**: no batch 8.14 module is one of those declarations, and the user's default in Q7 keeps the jobs in the matrix. Conditions on that: (a) the red jobs are exactly those known pairs, each recorded with its log line; (b) each new or changed batch 8.13/8.14 heavy module (list of C1) is checked green by all six kernels; if one of them is in a shard where a Q7 kernel fails before it reaches the module, rerun, or record that kernel result for the module as missing and keep this condition open. Any other red kernel job, or a kernel that rejects a constant, is a blocker.

## Notes

- N1 (low): `twinSeqOrdinary` puts the bound `countP Op.adds ≤ intMax` on all three pairs, but the proof needs it only for `(unboundedForConcurrent, unbounded)`. The bounded and dropping twins agree on every script in the model, and no row says so (`twinSeq` stays open because of the unbounded pair). For those pairs, scripts with more than 2^31 adds (with takes in between) can run on the real library. Option: state the bound only for the unbounded pair (`p.1 = .unboundedConc → …`); the proof is the same.
- N2 (low): CE-0149 `possible_fix`. The sketch makes the lock wait of `nes.swap` uncancelable (inner `poll` under an outer `uncancelable`, `NH:122-125`), and the record says the opposite. Correct the sentence, mark the sketch "not verified", or use the cell variant of section 4.
- N3 (low): CE-0149 has no fixed twin in the model (the v3.6.4 `swap`, one lock section) run on the refuting schedule. The v3.6.4 reproducer run (0/200) shows the cause on the real library. Optional, as review 33 N3 (3) was for CE-0148.
- N4 (info): `hsSwapOwnV` identifies a swap result by resource index, not by the allocating fiber; documented in the Props header. If a later track proves the statement for a fixed twin, strengthen it first (for example, scripts with distinct indices, or an instance table that records the allocating fiber).
- N5 (low): the finalizer throw-vs-raise candidate (track N8 N4) is carried a second time because a fixed twin needs `Model/Bracket.lean`. Give it its own track with a planned heavy rebuild, or record a decision to leave it.
- N6 (info): `wiki/log.md` entries of tracks Q9 and N9 keep one blank line between entries.
- N7: confidence 0.85. Facts come from reading code, diffs, `gh` output and the Scala source, not from a build. No CI run has finished on a commit that contains `0347a04`, so no green run has built the Q8, N8, Q9 or N9 heavy modules. Reproducer outputs, spike counts and probe tables are copied from the records, not verified.

## Metrics

- This batch: 2 new rows judged: 2 FAITHFUL (1 proven: `std.Queue.twinSeq.ordinary`; 1 refuted: `std.Hotswap.swapReturnsOwn`). Re-checked: `std.Queue.Concurrent.seqSpec`, `std.Queue.Async.seqSpec` (proofs changed, types not), `std.Dequeue.zeroCapacityFifo` (record, note): FAITHFUL.
- Phase 8 (reviews 21–34): 38 distinct rows judged: 38 FAITHFUL (7 proven, 16 refuted, 15 open), 0 HOLLOW (review 33 count plus 2 new rows).
- Registry (all phases): 131 entries; 10 proven, 28 refuted, 93 open (recounted).
- Inventory: no row moved; 28 rows list a new entry (22 Queue, 6 Hotswap).
- Bug records: CE-0149 new (CE-0150..CE-0164 unused).
- Real library (copied): Q9 41355/41355 pairs (v3.7.1, series/3.x); CE-0149 181/200 and 93/200 on v3.7.1, 0/200 on v3.6.4; CE-0148 k = 4 16/20 and 19/20 on v3.7.1.
