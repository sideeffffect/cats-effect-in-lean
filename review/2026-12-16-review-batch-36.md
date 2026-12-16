# Review batch 36 (2026-12-16): Phase 8 batch 8.16 gate (tracks Q11 and N11)

Reviewer: independent agent. It did not write the code. It read the diff `97778e2..dffe0ba`: `P8/OneChildHarness.lean`, `P8/QueueHI.lean`, `P8/DequeueHI.lean` (new), `P8/QueueConcCore.lean`, `P8/QueueConcChild.lean`, `P8/QueueProgPos.lean`, `P8/QueueProg.lean`, `P8/QueueConcSpec.lean`, `P8/QueueAsyncSpec.lean`, `P8/QueueTwinSeq.lean`, `P8/QueueTwinSeqOrdinary.lean`, `P8/QueueSpecSteps.lean`, `Props/Phase8/FinalizerThrowRaise.lean`, `P8/FinalizerThrowRaise.lean`, `Model/Bracket.lean` (`bracketFullIO`, `bracketCaseIO`, `bfBody`, `bfK`, `relA`, `callFn`, `callLeaf`; not changed in the range), `Props/Phase7/Dequeue.lean` (`henv`, `runs`, `DqQueueTwinV`; not changed), `Registry.lean`, `RegistryHeavy.lean`, `lakefile.lean`, `bugs/CE-0160.yaml`, `bugs/CE-0144.yaml`, `reproducers/CE-0160/Repro.scala`, `spikes/n11-probe/Probe*.scala`, the raw notes of tracks Q11 and N11, decisions 103–104, the wiki changes, and the Scala source at `v3.7.1`, `v3.7.0`, `v3.6.0`, `v3.6.3`, `v3.5.7` (`git -C ~/Projects/cats-effect show <tag>:<path>`; HEAD of that checkout not changed). It did not run a build, Lean, a test, sbt, scala-cli or the difftest. Read-only commands only: `git log`/`git diff`/`git show`/`git fetch`, `grep`, a Python count of the registries and the inventory; `gh run list`, `gh run view` on this repository; `gh issue view` (read only) on `typelevel/cats-effect`.
Reviewed commit: `dffe0ba`. Range: `97778e2..dffe0ba` (track Q11 `ab8a113`, `2f33650`, `2c1526a`; track N11 `08390ae`; merges `292231c`, `dffe0ba`).
Rubric: `AGENTS.md` sections 5 and 6 (MIRROR, PROPERTY, SETTLED, wrong-function test; when unsure, the answer is no); decisions 27, 53, 58, 101–104; review batch 35 (conditions C1–C2, notes N2, N3, N5).
Abbreviations: `IO` = `core/shared/src/main/scala/cats/effect/IO.scala`, `R` = `kernel/shared/src/main/scala/cats/effect/kernel/Resource.scala`, `IL` = `core/shared/src/main/scala/cats/effect/IOLocal.scala`, `GC` = `kernel/shared/src/main/scala/cats/effect/kernel/GenConcurrent.scala`, `P8` = `CatsEffectInLean/Proofs/Phase8/`.

## Summary

| # | Entry | Status | MIRROR | PROPERTY | SETTLED | Wrong function | Verdict |
|---|---|---|---|---|---|---|---|
| 1 | `std.Queue.Concurrent.seqSpec` (Q11 refactor) | proven | yes (mirrors unchanged; `qHI.env` = `envOfG qG` by `rfl`) | yes (Props unchanged) | yes by reading (type not in the diff; C1) | unchanged (battery) | **FAITHFUL** (stays) |
| 2 | `std.Queue.Async.seqSpec` (Q11 refactor) | proven | yes | yes | yes by reading (C1) | unchanged | **FAITHFUL** (stays) |
| 3 | `std.Queue.twinSeq.ordinary` (Q11 refactor) | proven | yes | yes | yes by reading (C1) | unchanged | **FAITHFUL** (stays) |
| 4 | `std.Queue.twinSeq.finite` (Q11 rebuild) | proven | yes | yes | yes by reading (file not changed; C1) | unchanged | **FAITHFUL** (stays) |
| 5 | `std.Queue.twinSeq` (`twinSeq_false_model`, Q11 refactor) | open | yes | yes | open is correct (review 33) | unchanged | **FAITHFUL** (stays, open) |
| 6 | `core.IO.guaranteeCase.finalizerErrorKeepsPrimary` (now a conjunction) | refuted (CE-0160) | yes (`IO:370-371`, `:1826-1830`, `:523-530`; model unchanged) | yes (narrower antecedent valid for a refutation) | yes by reading (both parts refuted, kernel outcome sets; C1) | witnesses `raise_sat`, `bc_raise_sat` | **FAITHFUL** |

This batch: 1 changed row judged (row 6: FAITHFUL, refuted). 5 earlier rows re-checked after the Q11 refactor: all stay FAITHFUL. Row 6 closes review 35 N2.
Audit (recounted from both registries, `{ id :=` and `status :=`): **133 entries, 11 proven, 29 refuted, 93 open** (`Registry.lean` 112: 2/22/88; `RegistryHeavy.lean` 21: 9/7/5). Same as review 35: no row changed status.
Inventory: 3255 rows (1863 excluded, 1305 todo, 87 modelled). `inventory/inventory.csv` is not in the diff: no status change, no new entry id.
Bug records: none new. CE-0160 and CE-0144 got new `functions` lines (section 3). Blockers: none. Gate batch 8.16: **PASS on conditions C1, C2** (section 6).

---

## 1. Track Q11: the harness-generic core

### Theorem types (decision 104)

- `git diff 97778e2..dffe0ba -- CatsEffectInLean/Props/Phase7 CatsEffectInLean/Proofs/Phase7 CatsEffectInLean/Model CatsEffectInLean/Std` is empty. The only `Props` change in the range is `Props/Phase8/FinalizerThrowRaise.lean` (track N11, section 2). So every registered Queue proposition and every Phase 7 queue theorem is unchanged.
- The statement lines of `concSeqSpec_proven` (`P8/QueueConcSpec.lean:312`), `asyncSeqSpec_proven` (`P8/QueueAsyncSpec.lean:267`), `twinSeqOrdinary_proven` (`P8/QueueTwinSeqOrdinary.lean:61`), `twinSeqFinite_proven` (`P8/QueueTwinSeqFinite.lean:33`) and `twinSeq_false_model` (`P8/QueueTwinSeq.lean:127`) are not in the diff. `QueueTwinSeqFinite.lean` has no diff at all.
- The `RegistryHeavy.lean` entries of these rows did not change (`prop`, `thm`, `status`); the diff adds only the three new modules to `heavyModules`.
- The changed statements are intermediate lemmas, none registered: `concQQ`, `asyncQQ`, `concProgress`, `asyncProgress`, `same_of_qq`, `sameResults_of` now say `QQ (specRun r [] s)` instead of `QQ r s`, and `childA`, `childS`, `childB`, `childU`, `mkChildI` now give `ChildI qHI o (specRun r [] s₀) (s₀.map Op.toVal)`. `QQ Sp ob` is `evs ob.out = Sp.1 ∧ ob.summary = (if Sp.2 then .blocked else .done (.succeeded .unit))` (`QueueConcCore.lean:1034-1036`): with `Sp = specRun r [] s` it is the old `QQ r s` by definition. `qq_seq` still reads `Props.Phase7.Queue.events`. `BKe` is `BK r s₀ out q []` by `Iff.rfl` (`bk_nil_iff`). Answer: **types unchanged**.

### No hidden assumption

- `Harness` (`P8/OneChildHarness.lean`) has the fields `N`, `env` and 17 `Prop` fields (8 root join `MStep`s, 5 `FChain`s after the child is done, 3 child-end `MStep`s, `woken_resume`). No field has a default value. So every instance must give a term for each field.
- `qHI` (`P8/QueueHI.lean`) gives each field from an existing lemma (`QueueFam3.j0_jp1_M` .. `jp7_jp8_M`, `j0_done_D`, `jp4_done_D`, `jp7_res_D`, `jn_cn_D`, `cn_dr_D`, `QueueFamL.end_none_L`, `end_init_L`, `end_wait_L`, `QueueFam2.rootWokenG_resume`). These modules are not in the diff, so these are the lemmas of tracks Q3–Q7 that earlier reviews accepted. Lean accepts the structure only if each lemma type is definitionally the field type; the `*_eq` lemmas (`rfl`) show that `qN` gives the old families. `env := envOfG qG`, and `qHI_env` is `rfl`.
- The core takes `HI` and a `ChildI HI o Sp ss` as arguments, not as hypotheses of a registered theorem. Each registered theorem instantiates `HI := qHI` and builds `ChildI` from the per-kind `Disp` lemmas (`mkChildI`). The `change outcomesP {} cmm qHI.env _ ob at hrun` steps are definitional (`runs k … = outcomesP {} cmm (henv …) …`), so the kernel checks them.
- `Sp` is a free value in the core, but `ChildI` ties it to the child: `BlkX`, `CNorm` and `init` state the trace against `Sp`, and the instance gives `Sp = specRun r [] s₀`. A wrong `Sp` cannot give a `ChildI`.
- No forbidden construct in any changed `.lean` file (`grep` for `sorry`, `admit`, `native_decide`, `bv_decide`, `ofReduceBool`, `axiom`, `implemented_by`, `extern`, `skipKernelTC`, `partial def`, `notation`, `unsafe`: matches only in registry strings).
- Answer: **no hidden assumption** (by reading).

### `DequeueHI.dHI` uses the real Dequeue model

- `denv := henv PQueue.natLe` (`abbrev`); `henv le` is the environment of every Dequeue statement (`Props/Phase7/Dequeue.lean:390-396`: `runs le … = outcomesP {} counterMaskModel (henv le) …`; the rows use `PQueue.natLe`, `:576`, `:608-617`). `dHI_env : dHI.env = henv PQueue.natLe := rfl`.
- `dhenvAt` is a hand-written dispatcher, but `dhenv_callV_lib : denv.callV (2 * valToNat c + 1) = dhenvAt c` is proved by `simp only` with the real `Dequeue.env`, `Dequeue.call?`, `Dequeue.DL.ofId?`, `Dequeue.objOf?`, `PQueue.*`, `QueueFactory.*`, `QueueConcurrent.*`, `QueueAsync.*`, `DH.ofId?` and `rfl`. So it is an equation about the real decoder, not a second model (same pattern as the `SeqEnv` equations accepted in review 23). The `dequeueProfile` tactics only build proof terms; the kernel checks them.
- `dN` takes `DH.joinNext`, `DH.joinRec`, `DH.cancelNext`, and `drainIO`, `scriptIO o 0` from `Props.Phase7.Dequeue` (opened namespace; `Props.Phase7.Queue` is not opened in this file). All 17 fields of `dHI` are theorems `d_*` proved by `dfsym_step`, `dfsym_run n` or `dmsym_eq`; none is a hypothesis.
- The four root starts use `rootIO (.dq cap) 0 …`, `rootIO .dqU 0 …`, `rootIO (.q (.boundedConc cap)) 0 …`, `rootIO (.q .unboundedConc) 0 …`: variant 0, as `dqQueueTwin = DqQueueTwinV 0`. They are not used by a registered theorem yet.
- Answer: **real decoder and model** (by reading; C1).

### Plan Q12–Q15

- The order (generic child builder, Queue ops in `DH`, Dequeue ops, bridge and progress) follows the structure of the Queue proof and the shape that `dHI` now covers. The `seqSpec` part needs the `BankersQueue` list invariant and the `tryOfferN`/`tryTakeN` loops; "medium risk" is honest. The estimate (4–5 tracks) is a judgment; I did not check it.
- Two points to add (N2, N3): `queueTwin` is weak by its own registry note (one fiber cannot show the `size - 1 < capacity` difference), so `seqSpec` (with the decision 63 battery) gives more evidence per track; and each Q track adds heavy modules to a CI audit job that already ran out of time (section 5). The plan should budget CI time before Q12 adds modules.

### Verdicts entries 1–5

The mirrors, props and theorem types did not change; only the proof route changed, and the new route has no assumption that the old one did not have. Wrong-function results of the earlier reviews stay valid (they depend on the statements only). Entries 1–4: **FAITHFUL** (proven, stays). Entry 5: **FAITHFUL** (open, stays). All five depend on C1 for the rebuilt proofs.

## 2. Track N11: `core.IO.guaranteeCase.finalizerErrorKeepsPrimary` (review 35 N2)

### MIRROR

- `IO#bracketCase` at `v3.7.1` (`IO:370-371`) = `IO.bracketFull(_ => this)(use)(release)`. `IO.bracketFull` (`IO:1826-1830`) = `IO.uncancelable { poll => acquire(poll).flatMap { a => IO.defer(poll(use(a))).guaranteeCase(release(a, _)) } }`. `guaranteeCase` (`IO:523-530`) calls `finalizer(Outcome.errored(e)).reportError` in the `onError` handler (`IO:527`).
- `Model/Bracket.lean` is not in the diff. `bracketCaseIO src use rel = bracketFullIO (constThis src).id use rel` (`:299`); `bfBody` on `.poll m p` calls `acq` (here `_ => this`) and continues with `bfK` (`:419`); `bfK` on `a` gives `guaranteeCaseIO (.deferUse use a m p) (relA rel a).id` (`:422`), and `deferUse` is `Delay(thunk).flatMap(ev)` = `IO.defer(poll(use(a)))` (`:323-324`). `callFn` on `relA rel a` calls `rel` on `(a, oc)` (`:363-366`). So the release call is the finalizer call of `guaranteeCaseIO`, with the same `andThen` throw path that review 35 checked. Answer: **yes**.

### PROPERTY

- Promise: the `IO#bracket` Scaladoc example (`IO:308-325`: use raises `foo`, release raises `bar`; "the resulting `IO` will raise error `foo`, while the `bar` error gets reported on a side-channel"), and the review 35 sources (`IO:527` with `40a7dde791`, `4764d05e48`; issue #1494). The sentence `IO:305-306` against it is quoted in `bugs/CE-0160.yaml` since review 35 N1.
- `bracketCaseKeepsPrimary` quantifies over every environment with `LibEnv`, every source with `ioOf s = IO.pure(a)`, every `use` with `UseRaises` (returns `IO.raiseError(e1)`, no effects), every `rel` with `FailsWithOn` on `(a, Errored(e1))`, a program on `(a, Canceled)`, non-fatal `e1`, `t`, `WellFormed` of the source, `UserFnOK use`, `UserFnOK rel`. The conclusion is the same as in the first part.
- Narrower antecedent: for a refuted `∀ … → …` statement, each extra hypothesis makes the statement weaker, so its refutation is stronger. The source class `IO.pure(a)` with a raising `use` is exactly the Scaladoc example. `WellFormed` of `bracketCaseIO` as a root is never true (library closure `_ => this`, decision 58), so `WellFormed` of the source plus `UserFnOK` (`Props/Phase8/GuaranteeCaseBracket.lean:51`, already used by the `GuaranteeCaseBracket` rows) is the correct replacement. The `(a, Canceled)` hypothesis keeps the N5 A4 class out, as `CanceledProg` does (review 35 N3). Answer: **yes**.

### SETTLED

- `bracketCaseKeepsPrimary_refuted`: applies the statement to `env`, `ioOf`, `nat 1` (`IO.pure(7)`), use id 6, rel id 2 (throw), `e1`, `e2`, with `env_lib`, `useRaises`, `bcFailsWith_throw`, `bcCanceledProg 2`, `wellFormed`, `userFnOK 6`, `userFnOK 2`, and the outcome of `bc_throw_outcomes` (`decide +kernel`, `{Errored(E2), no report}`) through `outcomesPList_sound`. `summary = errored e1` meets `Errored(E2)`: contradiction. Sound by reading.
- The user-code change keeps the first part valid: `isErr` also accepts `(a, Errored(_))`, which `guaranteeCaseIO` never passes (its argument is an `Outcome` value); `userR 3` (ids 6, 7) changed from a throw of code 0 to `IO.raiseError(e1)`, and the first part never calls id 6. `env_opaque`, `userR_ok`, `userR_rn` are updated for the new case. The old outcome sets are still `decide +kernel` facts in the same module, so the build checks them again.
- The conjunction: `finalizerErrorKeepsPrimary_refuted : ¬ (A ∧ B)` is `fun h => guaranteeCaseKeepsPrimary_refuted h.1`. This is valid logic: `¬A` implies `¬(A ∧ B)`. Its type is exactly the negation of the registered `prop`. Each part also has its own refutation in the same light module, so the record's claim "each part is refuted on its own" is true. The registered theorem does not use the second part; this is fine for a refutation, but the audit prints the axioms of the registered theorem only. C1 adds `bracketCaseKeepsPrimary_refuted` to the axiom list (N4).
- Reproducer cases C and D already cover `bracketCase`; the condition did not change. Answer: **yes** (by reading; C1).

### Wrong-function test

- Not false for every function: `bc_raise_sat` (the raise form meets `UseRaises`, `FailsWithOn`, `WellFormed` of the source and the conclusion, exact set `{Errored(E1), [E2]}`). The other hypotheses of the witness are separate lemmas (`env_lib`, `bcCanceledProg 4`, `userFnOK 4`, `userFnOK 6`); the conjunction `bc_raise_sat` does not list them (N5, information).
- Not true for every function: the mirror itself breaks it (`bc_throw_outcomes`); the fixed twin meets it for both forms (`fixed_bc_throw_outcomes`, `fixed_bc_raise_outcomes`). **pass**.

Verdict entry 6: **FAITHFUL** (refuted, CE-0160). Review 35 N2 is closed. `core.IO.bracketCase` in the `rows` of the entry is now run by the statement.

## 3. CE-0160 and CE-0144 additions

### CE-0160: Resource cases E and F (finding N1)

- Claim (record `functions`, notes row T1, wiki `bracket-model.md`, `phase8-search.md` gotcha): `Resource.make` / `makeCase` / `onFinalizeCase` release functions have "the same cause as CE-0160 (`Resource.fold` uses `F.bracketFull`)".
- Source at `v3.7.1`: `Resource.make(acquire)(release)` = `apply(acquire.map(a => a -> release(a)))` (`R:900-902`), and `apply` keeps the built `F[Unit]` (`R:826-831`). So `make` calls `release(a)` **when the acquire finishes**, not after `use`. A `release` that throws, throws inside `acquire.map`: the acquire fails with `E2`, `use` never runs, nothing is reported. Reproducer case E (`Resource.make(IO.unit)(_ => (throw E(2)): IO[Unit]).use(_ => src)`) prints `Left(E2)`, nothing reported, by this eager call, not by `IO:527`. A `make` release cannot reach the `IO:527` path with a throw at all.
- `onFinalizeCase(f)` = `Resource.makeCase(F.unit)((_, ec) => f(ec)).flatMap(_ => this)` (`R:443-444`). The probe `T2a` uses `f = _ => throw E2` for every exit case. `IO.bracketFull` passes `release(a, _)` to `guaranteeCase`, which calls it eagerly with `Outcome.canceled` (`IO:525`), so `T2a` throws on that eager call (the N5 A4 class), also before `use` runs.
- Only `makeCase` (or `onFinalizeCase`) with a release that throws **for `Errored` only** goes through `IO:527`: probe `T4a` (`spikes/n11-probe/Probe.scala:124-126`). The notes do not record the output of `T4a`.
- Effect: case E and the `make` part of the claim are wrong about the cause. Case F (raise form) is fine. The reproducer condition (`A ≠ B || C ≠ D`) does not use E or F, so `REPRODUCED CE-0160` and the verdict do not change. The record should (a) replace `make` by `makeCase`/`onFinalizeCase` with a release that throws only for `Errored`, (b) change case E to the `T4a` program (or remove E and F), and (c) record the `T4a` output.
- The eager `release(a)` in `make` is not a new bug candidate: a user function that throws when the program is built is the N5 A4 / N10 R2 class (no sentence promises a lazy call). It leaks the acquired resource in that case (the acquire ran, no release is registered); that is information for the wiki, not a record.

### CE-0144: `IOLocal#asLocal`

- `IL:247-269` at `v3.7.1`: `asLocal.local(iob)(f) = self.modify(e => f(e) -> e).bracket(Function.const(iob))(self.set)`; `asLocal[F].local` the same through `FMC.bracket`. A throwing `f` runs inside the `IO.Local` function of `modify` with no `try` (`IOFiber.scala:1061`), so it is the CE-0144 cause. Adding the path to the record is correct.
- Correction (N6): `asLocal` (the `IO` version) exists since `v3.6.0` (`IL:243` at `v3.6.0` and `v3.6.3`; not in `v3.5.7`); only `asLocal[F]` is new in `v3.7.0`. The record line and the wiki say "new in 3.7.0" for both.

## 4. N11 round table

| Row | Outcome of the track | Judgment |
|---|---|---|
| S1 `cancelableTakeTests` on `Dequeue.unbounded`, `PQueue.unbounded`, bounded twins | 200 rounds each, no loss | "agree, not stated" accepted. A probe count is not proof, but there is no candidate. |
| S2 synchronous-queue test on `Dequeue.bounded(0)`, `PQueue.bounded(0)` | 300 rounds each, no loss | accepted |
| S3 `Supervisor#supervise` racing the release | 490 rounds, no body after release | accepted |
| T1 Resource release throw vs raise | "same cause as CE-0160", added to CE-0160 | partly wrong: right for `makeCase`/`onFinalizeCase` with an `Errored`-only throw, wrong for `make` and for case E (section 3, N1) |
| T3 `IO#onError(pf)`, `pf` throws vs raises | both `Left(E2)` | accepted: `onError` (`IO:605-606`) = `handleErrorWith(t => pf.applyOrElse(t, …) *> IO.raiseError(t))`; a raising `pf` and a throwing `pf` both end in `E2`; no asymmetry |
| P1 `parTraverseN_` returns under a masked self-cancel, `parTraverseN`, `parTraverse`, `parTraverse_` hang | not filed (class of #3396) | **accepted**. `parTraverseN_` resurfaces with `poll(F.canceled)` (`GC:321-325`); under an outer `uncancelable` the cancel is kept and the region end observes it, so it is not worse than the others. The others follow the `canceled *> never` idiom; a hang under a masked self-cancel is the known class of track N7 row T (#3396, read: "Timeout on a canceled IO", closed). No sentence promises that the twins agree under a mask. Note: the twin difference is real; record it in the `parTraverse` wiki as a known twin difference so that a later round does not search it again (N7). |
| L1 `asLocal.local` with a throwing `f` | added to CE-0144 | accepted (section 3), with the version correction N6 |
| A1 `AtomicCell#modify`, `evalModify`, `evalUpdate` throw vs raise | agree | accepted; the `Concurrent` implementation is `private[effect]` and not reachable from `IO` |

Duplicate searches of round 11 (10 queries, 0 results each, plus "IOLocal" and the PR searches): enough for section 6 of `AGENTS.md`, because no record was filed.

## 5. Review 35 conditions and CI (state at 2026-12-16, `gh run list`, `gh run view`)

| Run | Workflow | Commit | State |
|---|---|---|---|
| `49787691224` | CI | `dffe0ba` | pending |
| `49780789709` | CI | `08390ae` | in progress |
| `49776172413` | CI | `97778e2` | cancelled |
| `49773529502` | CI | `7e1ec65` | cancelled |
| `49752443708` | CI | `dfeefc7` | cancelled: every job green except "Heavy proofs audit (roots, audit_heavy, axioms)" (started 09:34, cancelled 11:05 at the 90-minute limit) |
| `49715771495` | CI | `3ad2cc1` | success; its heavy audit took 76 minutes (05:01–06:17) |
| `49726404850` | Paranoid kernel check (heavy proofs), sharded | `277680e` | in progress |

- **Review 34 C1 and review 35 C1: not met.** The last green heavy audit is on `3ad2cc1` (track Q7). Since then the audit of tracks Q8, Q9, Q10, Q11 and N8, N9, N10 has not finished on CI. On `dfeefc7` all per-module heavy jobs were green; only the aggregate job (roots, `audit_heavy`, axioms) ran out of time. The previous green audit took 76 of 90 minutes, so a growth of the job is a likely cause; track T2 investigates.
- Review 34 C1 says: "If a heavy module fails or the heavy job runs out of memory or time, the verdict of its row is HOLLOW (not settled) until fixed". The job ran out of time, but it did not name a failing module. I read this as: no proof failed, and no row of reviews 33–36 is settled by CI yet. The verdicts in this file are "settled by reading". If C1 is not met at the batch 8.17 gate, these rows are HOLLOW (not settled) and that gate fails (C1 below).
- **Review 34 C2 and review 35 C2: not met.** No paranoid run on a commit that contains `dfeefc7`.

## 6. Gate judgment

**Batch 8.16: PASS on conditions C1, C2.** No blocker in the code. Track Q11 made the coupling core generic with no new assumption, kept every registered theorem type, and gave a complete Dequeue harness instance on the real decoder. Track N11 closed review 35 N2 with a faithful `bracketCase` part, refuted on its own. The round table is correct except T1 (N1), which changes no verdict.

## Blockers

None.

## Conditions

- **C1** (batch 8.16 gate; replaces review 35 C1 and review 34 C1; must be met before the batch 8.17 gate): CI green on `dffe0ba` (run `49787691224`) or on a later commit that contains it (a cancelled run does not count), including the job "Heavy proofs audit (roots, audit_heavy, axioms)" with: `OneChildHarness`, `QueueHI`, `DequeueHI`; the changed `QueueConcCore`, `QueueConcChild`, `QueueProgPos`, `QueueProg`, `QueueConcSpec`, `QueueAsyncSpec`, `QueueTwinSeq`, `QueueTwinSeqOrdinary`; `QueueTwinSeqFinite`; `HotswapSwapOwnFixed` with its runs; the review 33–34 modules (list of review 35 C1); and the light module `FinalizerThrowRaise`. The printed axioms of `concSeqSpec_proven`, `asyncSeqSpec_proven`, `twinSeqOrdinary_proven`, `twinSeqFinite_proven`, `twinSeq_false_model`, `finalizerErrorKeepsPrimary_refuted`, `guaranteeCaseKeepsPrimary_refuted`, `bracketCaseKeepsPrimary_refuted`, `bc_raise_sat`, `raise_sat`, `dhenv_callV_lib`, `dHI`, `qHI` and of every theorem in review 35 C1 are a subset of `propext`, `Classical.choice`, `Quot.sound`. Track T2 may split, shard or speed up the audit job, but must not drop a module, a root or an axiom check from it (`AGENTS.md`: never weaken a CI gate). If C1 is not met at the batch 8.17 gate, the rows of reviews 33–36 that depend on these modules are HOLLOW (not settled) and that gate fails.
- **C2** (replaces review 35 C2): one `paranoid.yml` run and one sharded `paranoid-heavy.yml` run on a commit that contains `dffe0ba`; record each kernel × shard result in `raw/`. Only the three kernel jobs of `QUESTIONS.md` Q7 may be red, each recorded with its log line; each new or changed heavy module of C1 and `FinalizerThrowRaise` must be green on all six kernels (if a Q7 kernel fails before it reaches such a module, rerun, or record the result as missing and keep C2 open). Any other red kernel job is a blocker.

## Notes

- N1 (medium): CE-0160 Resource path. `Resource.make` calls `release(a)` when the acquire finishes (`R:900-902`, `R:826-831`), so a throwing `make` release fails the acquire; reproducer case E shows this eager call, not `IO:527`. `onFinalizeCase` with an always-throwing `f` (probe T2a) throws on the eager `Outcome.canceled` call (`IO:525`). Only `makeCase`/`onFinalizeCase` with an `Errored`-only throw (probe T4a) is the CE-0160 path. Fix the record `functions` line, change case E to the T4a program (or remove E, F), and record the T4a output. No verdict changes; the reproducer condition does not use E or F.
- N2 (low): plan Q12–Q15: `queueTwin` cannot show the known `size - 1 < capacity` difference with one fiber (its own registry note). Consider `seqSpec` first, or state why `queueTwin` first is still worth the tracks.
- N3 (low): CI budget. The heavy audit ran out of its 90 minutes before Q11 added three modules and a rebuild of the Queue chain. Before Q12 adds modules, track T2 (or Q12) must show a CI audit that finishes, without a weaker check.
- N4 (low): the registered theorem uses only the first conjunct. This is valid. Add `bracketCaseKeepsPrimary_refuted` to the axiom check (C1) so that the second part is also audited.
- N5 (info): `bc_raise_sat` lists only `UseRaises`, `FailsWithOn`, `WellFormed` of the source and the conclusion; `LibEnv`, the `Canceled` hypothesis and `UserFnOK` are separate lemmas in the same module. A witness that states all hypotheses in one conjunction is easier to check.
- N6 (low): `IOLocal#asLocal` exists since `v3.6.0`; only `asLocal[F]` is new in `v3.7.0` (#4438). Fix the CE-0144 `functions` line and the wiki line.
- N7 (info): P1 is a real twin difference under a mask (`parTraverseN_` ends, the others hang). Not a bug; record it as a known twin difference.
- N8: confidence 0.8. Facts come from reading code, diffs, `gh` output and the Scala source, not from a build. No CI run has finished the heavy audit on a commit after `3ad2cc1`, so the rebuilt Q8–Q11 and N8–N10 proofs are not checked by CI. Reproducer outputs and probe counts are copied from the records, not verified.

## Metrics

- This batch: 1 changed row judged: FAITHFUL (refuted: `core.IO.guaranteeCase.finalizerErrorKeepsPrimary`, now with a `bracketCase` part). Re-checked after the Q11 refactor: `std.Queue.Concurrent.seqSpec`, `std.Queue.Async.seqSpec`, `std.Queue.twinSeq.ordinary`, `std.Queue.twinSeq.finite` (proven), `std.Queue.twinSeq` (open): all FAITHFUL.
- Phase 8 (reviews 21–36): 40 distinct rows judged: 40 FAITHFUL (8 proven, 17 refuted, 15 open), 0 HOLLOW (no new row; all settled by reading, C1 open).
- Registry (all phases): 133 entries; 11 proven, 29 refuted, 93 open (recounted).
- Inventory: 3255 rows, no row moved, no new entry id.
- Bug records: none new (CE-0150..CE-0159, CE-0161..CE-0164 unused); CE-0160 and CE-0144 got new `functions` lines (N1, N6).
