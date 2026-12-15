# Review batch 24 (2026-12-15): Phase 8 batch 8.4 gate (tracks P3 and S) and Phase 8 gate

Reviewer: independent agent. It did not write the code. It read the Lean source (`Proofs/Phase8/ACEnv.lean`, `SymRunAC.lean`, `ACSeqDefs.lean`, `ACSeqStep.lean`, `ACSeqSpec.lean`, the segment headers of `ACSeqK0.lean`/`ACSeqK1.lean`, the statement in `Props/Phase7/AtomicCell.lean`, the statements and the keyed harness in `Props/Phase7/Supervisor.lean`, the diff of `Proofs/Phase7/SupervisorWitness.lean`, the registry diffs, `lakefile.lean`, `.github/workflows/ci.yml`), the three changed smoke tools (`SupSmoke`, `DispSmoke`, `HsSmoke`), the raw notes and logs of tracks P3 and S, the wiki, and the Scala source at `v3.7.1` (`~/Projects/cats-effect`, read only, HEAD `eb0cc258` not changed). It did not run a build, Lean, a test, sbt, scala-cli or a smoke tool. It ran only read-only commands: `gh run list`/`gh run view` (also `--log` of one job) on this repository; `git log`/`git diff`/`grep`; `python3 -I` replays of the LCG arithmetic of `tools/DispSmoke/Main.lean` (pure arithmetic, no project code); `python3 scripts/check_wiki.py`; `python3 scripts/check_forbidden.py`.
Reviewed commit: `6ec2b33` (`origin/main`). Range: `a51ddd0..6ec2b33` (gate record `55fc368`; track P3 `e5e861c`; track S `c654cc1`, merged in `6ec2b33`).
Rubric: `AGENTS.md` section 5 (MIRROR, PROPERTY, SETTLED, wrong-function test; when unsure, the answer is no); decisions 53, 58, 63, 69, 78, 79; review batch 23 (conditions C1–C4, notes N1, N2, N7).
Abbreviations: `SV` = `std/shared/src/main/scala/cats/effect/std/Supervisor.scala`, `AC` = `std/shared/src/main/scala/cats/effect/std/AtomicCell.scala`, `PS` = `CatsEffectInLean/Props/Phase7/Supervisor.lean`, `P8` = `CatsEffectInLean/Proofs/Phase8/`.

## Summary

| # | Entry | Status | MIRROR | PROPERTY | SETTLED | Wrong function | Verdict |
|---|---|---|---|---|---|---|---|
| 1 | `std.AtomicCell.seqSpec` | **proven** (heavy) | yes | yes (one fiber; user code is the behaviour table) | yes | decision 63 battery, 46 variants (kernel, Phase 7) | FAITHFUL |
| 2 | `std.Supervisor.closedNoRun` (restated, keyed) | open (note) | yes (keyed harness adds bookkeeping only) | **yes** (per `supervise` call, both `r`, all schedules, no new hypothesis) | open | part 2: `closedNoRun_v9` (kernel); part 1: `fa` without the `insertResult` gate breaks it by reading (N2) | FAITHFUL (statement) |
| 3 | queue family: `std.Queue.Concurrent.seqSpec`, `std.Queue.Async.seqSpec`, `std.Queue.twinSeq`, `std.Dequeue.seqSpec`, `std.PQueue.seqSpec` | open (note) | unchanged | unchanged | open | unchanged | FAITHFUL (statement), last verdict stands |

"Unchanged": the `prop` of the row 3 entries did not change in this range (`git diff a51ddd0 6ec2b33` of `Registry.lean`: only `note` strings). I checked each new note sentence against the harness (section 3).

This batch: 2 named rows judged (rows 1–2), 2 FAITHFUL (1 proven, 1 open). 5 rows with note-only changes keep their last verdict.
Audit (recounted from both registries, `status :=`): 116 entries, 7 proven, 19 refuted, 90 open. It agrees with the orchestrator.
Review 23 conditions: C1 closed (CI `49405966608` on `55fc368`, success). C2 closed by this review (section 2). C3 closed (section 4). C4 open (section 6).
New findings: the `twinSeq` note names an incomplete proof plan (N3). No new bug candidate.
Blockers: none. Gate batch 8.4: **PASS on condition C1** (CI on `6ec2b33`). Phase 8 gate: **PASS on conditions C1 and C4** (section 7).

---

## 1. Track P3: `std.AtomicCell.seqSpec` proven

### MIRROR

- The statement `acSeqSpecV 0` (`Props/Phase7/AtomicCell.lean:604-610`) runs `seqProg k fac (.nat init) ops` on `envB`: `factoryIO` (the `of`/`empty` mirror for `k = 0` `AsyncImpl`, `k = 1` `ConcurrentImpl`), then the script of library terms (`seqIO`, `opIO`). Track P3 changed no file under `Model/` or `Std/` (`git diff --stat`). Batch reviews of Phase 7 track A judged the mirror FAITHFUL. Yes.
- **Flag: the Scala check uses `AtomicCell.concurrent` (`private[effect]`) for `k = 1`.** `AC:133-139`: the public `of` matches on the instance. For an `Async[F]` it calls `AtomicCell.async`; otherwise it calls `AtomicCell.concurrent(init)`. `empty` calls `of(M.empty)` (`AC:148-149`). So for `IO` with its normal instance, the public path is always `k = 0`. The public path reaches `k = 1` only with a `Concurrent[F]` that is not an `Async` (for example `PureConc`, a user instance, or an explicit non-`Async` `Concurrent[IO]`). The statement covers both implementations on purpose (module doc: "for every `Concurrent[F]`: the two implementations must behave the same"). The check's call `AtomicCell.concurrent[IO, Long](init)` is the same code as the `case _` branch of `of`. `ConcurrentImpl` uses `Mutex.apply`, which has one implementation for every `F` (`Mutex.scala:68-74`), so no third path exists. Answer: the check tests the `k = 1` code path faithfully; the `k = 1` half is a public path for non-`Async` instances only. The spike README says "ConcurrentImpl via the private[effect] AtomicCell.concurrent"; it does not say that `IO` takes `k = 0` through the public API (N5, low).

### PROPERTY

- Unchanged since Phase 7 track A (batch 7.3 gate: FAITHFUL as a statement). Quantifiers: `k ≤ 1`, `fac ≤ 1`, every `init`, every script in the domain of `seqSpec`, every `fuel`, every `PChoice` schedule. The only hypotheses are domain bounds (`k ≤ 1`, `fac ≤ 1`, `seqSpec init ops = some (t, fin)`). User code is the behaviour table `BH`: pure `+n`, raise, and effects that emit a marker, cede `j` times for any `j`, then succeed or raise. So user code can raise and suspend. It cannot race with a cancel: the registered scope is one fiber. The concurrent claims are statements 2–4. Yes. Count the row as "proven, one fiber, user code = behaviour table".

### SETTLED

- **Theorem type.** `acSeqSpec_proven : CatsEffectInLean.Props.Phase7.AtomicCell.acSeqSpec` (`P8/ACSeqSpec.lean:21-22`), exactly the registered `prop`. `RegistryHeavy.lean` entry: `status := .proven`, `thm := `CatsEffectInLean.Proofs.Phase8.ACSeq.acSeqSpec_proven`. The entry left `Registry.lean`. `ACSeqK0`, `ACSeqK1`, `ACSeqSpec` are in `heavyModules` and in lean_lib `HeavyProofs` (`lakefile.lean`).
- **Proof shape (read).** `acSeqSpec_of_segs (S0 : Segs 0) (S1 : Segs 1)` (`P8/ACSeqStep.lean`): case split `k = 0 ∨ k = 1` and `fac = 0 ∨ fac = 1` from the hypotheses (`omega`); `initOf`/`initEmpty` reach the boundary `bnd k init ops [] []`; `hB` does a case split on the rest of the script: `[]` → `endSeg` (`EndDone a out`), `o :: rest'` → `stepSeg` (next boundary). `SingleFiber.halts_of_good` gives `Q` for every halt. Sound by reading.
- **`stepSeg`.** A full case analysis of `stepSpec` (`split at h` on every `match` and `if`; impossible branches by `cases h`). Each case uses one segment of `Segs k`. The kernel checks that the split is complete, so no op of the domain is missed.
- **Flag: segment hypotheses `hf` and `¬ isLibId f`.** They are hypotheses of the segment theorems, not of `acSeqSpec`. `stepSeg` gets `hf : BH.ofId? f = some h` from the `split` of `stepSpec` (the branch condition), and `¬ isLibId f` from `notLib_of_ofId hf` (a proof: `BH.ofId?` returns `some` only on even ids; `isLibId` is true only on odd ids). So no assumption leaks into the theorem. Yes.
- **Flag: decoder copies in `ACEnv.lean`.** As in batch 23: `goStepP`, `goAtP`, `goUserP` are copies with proofs of equality to the mirrored dispatcher: `go_succP` (`funext`; `simp only [goStepP, MP.callP_eq, BP.callP_eq]; rfl`), `go_libP` and `go_userP` (`rw [go_succP]`; `simp only [...]`; `rfl`), `envB_eq : envB = envOfG (AtomicCell.dispatch.go behavedU) := rfl`. The theorem type mentions only `envB`. A wrong copy makes a segment fail, not a false theorem.
- **Flag: `sym_run` generalization.** `Profile` and `sym_run_ac` are meta code (`SymRunAC.lean` has no `partial def`; the 10 `partial def`s stay in `SymRun.lean`). The kernel checks each segment term. `check_forbidden.py` exit 0.
- **Cede loop.** `cfStep` (one turn, for every `LoopCtx`) by `sym_run_ac`; `cfLoop` by structural recursion on `j` (`RunF.refl`, `RunF.trans`). Effects with any number of cedes are covered. `Inv.cready` is part of the kernel-checked `SingleFiber` lemma.
- **CI.** Run `49426386020` on `e5e861c`: "Heavy module (ACSeqK0)" success (26:27 min), "Heavy module (ACSeqK1)" success (25:34 min), "Heavy proofs audit (roots, audit_heavy, axioms)" success. Its log shows `axiom-audit-allow: propext,Classical.choice,Quot.sound` and a sandboxed build of `ACSeqSpec`. "Lean build and proof checks" success (`ACSeqStep` is in the default target through `Registry.lean`).

### Wrong-function test

- Kernel: the decision 63 battery of Phase 7 (`AtomicCellBattery{A,B,C}.all_checks`, 46 variants; CI run `49426386020`: all three jobs success). A broken `get`, `set`, a function run twice, a lost update or a wrong answer breaks the statement.
- Escape: a run that never halts gives no observation (the per-run form of every `seqSpec`, batch 22). Track P3 did not add the N1 corollary (every script has an observation) and gives a reason (needs a progress lemma). `AtomicCellWitness.seq_sat` and `v0_*` give non-vacuity for chosen scripts. N1 stays open (low).
- Verdict: the test passes.

### Real-library check

`spikes/atomiccell-seq/AtomicCellSeqCheck.scala` (read): `k` in 0..1, `fac` in 0..1, `init` in {0, 5}, scripts of length ≤ 3 over 15 ops and ≤ 2 over 25 ops: 32,288 runs; FIFO executor, `TestControl` 2 seeds, default runtime. Results copied from the README and the raw note: all pass on v3.7.1 and `3.7.1-89-de84c01`. I did not run it.

Verdict entry 1: **FAITHFUL** (proven; one fiber; user code = behaviour table).

### Not done by track P3 (accepted)

- Review 23 N1 (corollary of non-vacuity per script): not done; reason given (a progress lemma). Stays a low note.
- Review 23 N2 (kernel wrong-function row for Mutex statement 10): not done. The reason is correct: the `Mutex` mirror has no variant parameter, so a reentrant variant needs a model change. Stays a low note.

## 2. Track S: `std.Supervisor.closedNoRun` restated (review 23 C2)

### MIRROR: does the keyed harness change library behaviour?

I compared each keyed arm of `HLam.call` with its plain arm (`PS`, `HLam.call`):

| Keyed | Plain | Difference |
|---|---|---|
| `newCellsK k` | `newCells k` | two more `allocRef (listV [])` (cells 5, 6) |
| `afterCellsK aw r cv v` | `afterCells` | the same `useIO aw rs cv v`; `bodyK.id`, `lateKK` |
| `bodyK`, `bKidsK`, `lateKK` | `body`, `bKids`, `lateK` | `kidsFromK` instead of `kidsFrom` |
| `kidsIOK` | `kidsIO` | the same children, the same order and conditions; `.delay tick` before each call |
| `callK s p j` on `.nat n` | `.attempt (superviseOf s j)` | `superviseOfK s j n`: the same `superviseIO sp`, source `srcK s j n` |
| `rejK`, `nextK` | `rej`, `next` | `flagK j n` instead of `flag j` |
| `cBodyK j n` | `cBody j` | `enterK j n`, then the same `cRun j m pp` |
| `cKidsK s j` | `cKids s j` | `kidsFromK` |
| `enterK j n` | `enter j` | the same two effects, plus starts of call `n` in cell 5 |
| `flagK j n` | `flag j` | the same effect, plus flag of call `n` in cell 6 |
| `ioOf (srcK s j n)` | `ioOf (src s j)` | `childIOK s j n` instead of `childIO s j` |

- The library code (`superviseIO`, `useIO`, the state, the restart loop `SV:194-221`) is the same term. The library receives `fa` as an opaque source and runs `ioOf` on it.
- `tick` is one user call (`.delay`), so it is atomic: it reads the length of cell 5 and appends `0` to cells 5 and 6 in one step. Two fibers cannot get the same `n`.
- **Restart keeps the key.** The key `n` is a field of the closure value `srcK s j n`. `SV:198-221` restarts with the same `fa`, so a restart runs `childIOK s j n` again and `enterK j n` counts under the same `n`. A rerun of a parent's `fa` runs `cKidsK s j` → `kidsFromK` → new `tick`s → new keys. This is what review 23 asked for.
- The harness adds steps (one `tick` per call) and two cells. Extra steps add schedule points; the statement quantifies over all schedules of `runK`, so no case is lost. The cells are harness-private: `WellFormed` (decision 27) gives user code no way to forge a `Ref` handle, and user code never receives cells 5 or 6.
- The plain `prog` never builds the tags 22–35 (`git diff`: `prog` is unchanged), so the other 6 statements and their proofs do not change. CI must confirm the rebuilt `SupervisorWitness` and `SupervisorRestartWitness` (C1).
- Answer: **yes**. The keyed harness adds only bookkeeping.

### PROPERTY

- Part 1 (`PS`, `supClosedNoRunV`): for every call number `n`, `rejectedC s n = 1 → runsC s n = 0`, on the final state of `runK` for every `fuel` and `cs` (so on every state of every run). This states `SV:97-98` ("Trying to start an effect with this method on an already finalized supervisor results in an error") per call: the call that raised started nothing. Restarts of an accepted call are counted, but `rejectedC n = 0` for an accepted call, so they cannot make a false violation. The track R counterexample (a second `supervise(child j)` from a restarted parent) now has its own key, so it is not a violation.
- Quantifiers: `u`, `ho`, `aw`, `r` (both values), `cv`, `ws`, `ps`, `b`, `fuel`, `cs`, `n`, `j`. Hypotheses: `IsOrder ho`, `cv ≤ 1`, `AllWF` (the same as the first form). No new hypothesis.
- Part 2 is the same text as before, on `runK`: done `Succeeded(())`, `ps[j] = late`, `j < k` → `rejected s j = 1`. `flagK` sets cell 3 at `j` as `flag` does. A late child is supervised once (only `lateKK` calls `kidsFromK ps s late 0`), so the per-index form is correct for part 2. Still meaningful: `closedNoRun_v9` breaks it.
- The first form stays as `supClosedNoRunIdxV`, not registered, with a docstring that says why it is false. Correct: no `_refuted` theorem and no bug record.
- Answer: **yes**.

### Wrong-function test

- **Part 2 (kernel):** `closedNoRun_v9 : ¬ supClosedNoRunV 9` (`add` ignores the close; a late `supervise` succeeds, `rejected 0 = 0`). It now uses `runK` and the new quantifier order (`… 600 [] 0 0`).
- **Part 1 (by reading only):** no variant of the mirror breaks part 1. Variant 9 satisfies part 1 trivially (no call is rejected). The natural wrong function is a `supervise` that does not gate `fa` on `insertResult` (`SV:304-311`): the started fiber runs `fa` at once, `state.add` returns `false`, and `supervise` raises `IllegalStateException` (`SV:319-323`). On a late call, a schedule that runs the new fiber before the raise gives `enterK j n` and then `flagK j n`: `rejectedC n = 1` and `runsC n = 1`. Part 1 fails. The mirror has the gate (`Std/Supervisor.lean:35, :310, :538, :770`), so v3.7.1 does not do this. The answer to the question "is there a wrong function that breaks part 1": yes, "start the child, then raise" breaks it; but only by reading. N2 asks for a kernel row.
- Non-vacuity: `closedNoRun_sat` (with `AllWF`; done `Succeeded(())`, `rejectedC 0 = 1`, `runsC 0 = 0`, `rejected 0 = 1`) reaches the antecedent of part 1 and the conclusion of part 2. `closedNoRun_sat_accepted` (an accepted root child: `rejectedC 0 = 0`, `runsC 0 = 1`) shows that `runsC` counts starts, so part 1 can fail. It does not state `AllWF`, but it uses the same `p` and `u` as `closedNoRun_sat` (`ok_p`), so the hypothesis holds for it too.
- Verdict: the test passes (part 2 kernel, part 1 by reading).

### Smoke

`supsmoke` (read): statement 2 runs on its own `progK` run with the same input and the same schedule list (`runKOf`), part 1 on every state (`bad2K` over `calls s`), part 2 at the end. The `tick` steps shift the interleaving, so the keyed run of a seed is not the same interleaving as its plain run. Log (`2026-12-15-phase8-track-s-logs.md:9-10`): `supsmoke 6000 11000000 v0`: violations `#[0, 0, 0, 0, 0, 0]`, 7 = 0, hypothesis failures 0; first form: 13 plain runs, 13 keyed runs. The 13 track R seeds are inside `11000000..11005999`. `find` mode on each: keyed part 1 holds.

Verdict entry 2: **FAITHFUL** (statement; open). Review 23 C2 items: (a) yes, (b) yes, (c) yes, (d) yes (registry note keeps the history and the reason). **C2 closed.**

## 3. Track P3: notes of the five queue-family `seqSpec` entries

- The harness claim is correct. `SeqSpec` (`Props/Phase7/Queue.lean:552-555`), `SameResults` (`:574-575`), `DqSeqSpecV` and `PqSeqSpecV` (`Props/Phase7/Dequeue.lean:576`, `:682`) all use `runs … [s] [] (.join [0])`: the root starts one child that runs the script and joins it. Two fibers are live, so `SingleFiber` does not apply. Correct.
- The per-family missing lemmas (ScalaQueue state, ring buffer modulo `cap`, BankersQueue rebalance, binomial-heap minimum under `TotalOrderOn`) are the right invariants by reading of the statements. Correct.
- **`std.Queue.twinSeq`: the plan is incomplete.** The note says both directions "need the seqSpec proofs of both sides … or a simulation". `SameResults a b s` is `∀ o, runs a … o → ∃ o', runs b … o' ∧ …` and `runs` is `outcomesP` = `∃ fuel cs, runObsP … = some o` (`Model/Outcomes.lean:155-156`). `SeqSpec` of both sides only says that every halt has the spec observation. It does not give a halt of side `b`. The plan also needs, for every script, one halting run of each side (the N1 corollary: a progress lemma). Low (N3). I corrected the sentence in `phase8-proofs.md`. The registry note text belongs to the owner.
- Verdict: the 5 entries keep their last verdict (FAITHFUL as statements).

## 4. Track S: review 23 C3 (`dispsmoke`) and `hssmoke` draw

| Item | Asked | Found | Closed |
|---|---|---|---|
| Input draws | every value from high bits | `mk` reads `(x / 65536) % m` for `par`, `aw`, `n`, `k`, programs, submitters, modes, cancels, worker choices, `b`, `c`, map order, with `nx` between draws (`tools/DispSmoke/Main.lean:66-101`) | yes |
| Preemption draw | from high bits | `y = x / 65536`; `preempt` if `y % 6 == 0`, else `pick ((y / 6) % 4)` (`:34-43`) | yes |
| Coverage check | print, exit non-zero if a `(par, aw, n)` combination is missing; `schedCheck` | `required st` (triples after the statement's shape), `coverage`, exit 3 if a triple is missing, fewer than 500 patterns, no preemption-free seed or no two preemptions in a row (`:186-243`) | yes |
| Rerun | `dispsmoke 1000 <new base>` on v3.7.1 and twins 31/32 | `dispsmoke 1000 13000000 v0`: all triples drawn for every statement; open entries 0 violations, 0 hypothesis failures; refuted `awaitDrains` 415 (CE-0091), `noLostSubmission` 407 (CE-0090); twins 31, 32: 0 | yes |
| Record | `raw/` and `phase8-search.md` | track S logs and notes; `phase8-search.md` track S section | yes |

My replay (`python3 -I`, arithmetic only) of `sched` gives exactly 781 patterns, 575 seeds with no preemption and 1188 with two preemptions in a row over 5000 seeds. Expected values for `p = 1/6`: 561 and 1198. Over seeds `13000000..13000999`, `mk` draws all 6 `(par, aw, n)` triples (117 to 251 each). The seed-multiplier change (7919 → 2654435761) is also correct: with 7919 and 40 seeds, the first bit-16 draw is weak (track S note). `sched` still uses `seed * 31 + 7`, but its first output is after one more `nx`, and the replay shows a good spread. Statements `cancels` and `cancelStops` show "a cancel 0": they have no `cn` by their shape (`caseOf`: `cn := []`); `noDeadlock` has 290 cases with a cancel. Correct. **C3 closed.**

`hssmoke`: `gen` reads `x / 65536`, multiplier 2654435761; input check exit 3 below 2900 distinct 9-tuples. Log: 3000 of 3000 tuples, 64 of 64 pairs. Variant 11 still 0 of 200, variant 19 1 of 200. The kernel battery breaks both (`leaseSafe_v11`, `leaseSafe_v19`), so the statement is not hollow. The registry notes say this. Honest (batch 23 N5 closed for the draw; the sensitivity gap stays, N8).

## 5. Stale or wrong wiki text (corrected by me)

- `phase8-proofs.md`, Limits: the `twinSeq` plan also needs a halting run of each side (N3).
- `supervisor-model.md`: one line with this review's verdict (keyed statement FAITHFUL; part 1 breaks by reading only).
- `agent-workflow.md`: review log line for batch 24.

## 6. Phase 8 gate: review 23 C4 (independent kernels)

State at review time (`gh run list`, `gh run view`, 2026-12-15 02:03 UTC):

| Run | Workflow | Commit | Result |
|---|---|---|---|
| `49373652540` | Paranoid kernel check (schedule) | `63f257e` | failure: "The hosted runner lost communication with the server" (67 min) |
| `49405964684` | Paranoid kernel check (dispatch) | `55fc368` | failure: same annotation; step `lake check --paranoid` cancelled after 65 min |
| `49405971454` | Paranoid kernel check (heavy proofs, dispatch) | `55fc368` | in progress: "Heavy proofs export" success (2:46 h); "Kernel nanoda" **success**; default, lean-paranoid, lean4lean, con-ron, con-leche in progress |
| `49146449818` | Paranoid kernel check (heavy proofs, schedule) | `968c2c2` | success (last complete heavy run) |

- No run record for C4 exists in `raw/` yet.
- The orchestrator reports a local run where the nanoda kernel of the default target grew past 27 GB and was killed (exit 143), and that track K works on a fix. I did not verify this (no raw note). If it is true, the default failure is not a transient runner fault: it is reproducible, and no independent kernel has checked the default target since the last successful weekly run (2026-12-07, review 23 notes). The default target now holds the Phase 8 proofs `SyncHandoff`, `PollInFinalizer`, `MutexSeqSpec` and `ACSeqStep`.
- Review 23 C4 said that a runner failure for resources is not a blocker if recorded. With a known, reproducible cause, a record alone does not reach the purpose of C4. I tighten C4 (section 7). This does not change a CI gate or a workflow.
- `55fc368` contains `b559317` but not the batch 8.4 proofs (`ACSeqK0`, `ACSeqK1`, `ACSeqSpec`, the keyed `SupervisorWitness`).

## 7. Metrics

- This batch: 2 named rows judged: 2 FAITHFUL (1 proven: `std.AtomicCell.seqSpec`; 1 open: `std.Supervisor.closedNoRun`, restated). 5 rows with note-only changes keep their last verdict.
- Phase 8 (reviews 21–24): 23 distinct rows judged, 23 FAITHFUL (4 proven, 7 refuted, 12 open), 0 HOLLOW. Proven rows: `tryHandoff` (one scenario), `Mutex.lock.seqSpec`, `Semaphore.seqSpec` (one fiber, no user code), `AtomicCell.seqSpec` (one fiber, user code = behaviour table). No new bug record in batch 8.4 (CE-0142..CE-0159 unused).
- Registry (all phases): 116 entries; 7 proven, 19 refuted, 90 open (recounted). Counted FAITHFUL: 116 of 116 (entries outside this range keep the verdicts of the Phase 5–7 gate reports and reviews 21–23; I did not re-review them).
- Difftest: no new difftest run in this range.

## 8. Gate judgment

**Batch 8.4: PASS on condition C1.** No blocker. The `AtomicCell` proof is sound by reading; its theorem type is the registered statement; its decoder copies are proven equal; its segment hypotheses come from the case split, not from the theorem; CI on `e5e861c` built every module and the axiom audit passed. The `closedNoRun` restatement is FAITHFUL: the keyed harness adds only bookkeeping, restarts keep the key, part 1 states `SV:97-98` per call. Review 23 C2 and C3 are closed.

**Phase 8 gate: PASS on conditions C1 and C4.** Review 23 C1–C3 are closed. The gate can pass when C1 and C4 below are closed and the orchestrator confirms them. No new review is needed for that. A kernel that rejects a constant is a blocker and needs a review. Phase 9 needs a separate user decision (`AGENTS.md`).

## Blockers

None.

## Conditions

- **C1** (batch 8.4 gate and Phase 8 gate): CI green on `6ec2b33` (run `49443065732`, queued at review time) or on a later docs-only commit that contains it. It must include "Lean build and proof checks" (default target with `ACSeqStep`, `lake check`, axioms `propext`, `Classical.choice`, `Quot.sound` only), "Heavy module (SupervisorWitness)" (keyed `closedNoRun_sat`, `closedNoRun_sat_accepted`, `closedNoRun_v9`), the twin job with `SupervisorRestartWitness`, "Heavy module (ACSeqK0)", "Heavy module (ACSeqK1)" and the heavy audit. If a job fails for memory or time, report it; do not change a gate.
- **C4** (Phase 8 gate, independent kernels; replaces review 23 C4):
  (a) Run `49405971454` completes. Record the result of each of the 6 kernels in `raw/`. A kernel that rejects a constant is a blocker. A timeout or resource failure of one kernel: record it with the job log line.
  (b) Record the two default failures (`49373652540`, `49405964684`) and the local nanoda result (memory, exit code, command) in `raw/`.
  (c) One successful run of `paranoid.yml` on a commit that contains `6ec2b33`, after the track K fix. The fix must not remove a kernel, a constant, a module or a check, and must not change an allowlist (`AGENTS.md`: only the user can change them). A fix that splits the work into more jobs or gives a kernel more memory is allowed.
  (d) One run of `paranoid-heavy.yml` on a commit that contains `6ec2b33` (the next weekly run is enough), so that the batch 8.4 heavy modules are checked; record it as in (a).
  If (c) cannot pass without a change that only the user can make, write the question to `QUESTIONS.md` and keep C4 open.

## Notes

- N1 (low, from review 23): no corollary "every script has an observation" for the three proven `seqSpec` rows. It is also a missing part of the `twinSeq` plan (N3).
- N2 (medium): add a kernel wrong-function row for part 1 of `closedNoRun`: a mirror variant that runs `fa` without the `insertResult` gate (`SV:304-311`). On a late call with a schedule that runs the started fiber before the raise, `rejectedC n = 1` and `runsC n = 1`. Today part 1 breaks by reading only; `closedNoRun_v9` breaks part 2.
- N3 (low): `std.Queue.twinSeq` note: `SameResults` is `∀ o … → ∃ o' …` over `outcomesP`, so the `seqSpec` of both sides is not enough; each side also needs a halting run for every script. Wiki corrected; correct the registry note at the next registry change.
- N4 (low, from review 23 N2): no kernel wrong-function row for Mutex statement 10. Reason accepted (no variant parameter in the `Mutex` mirror).
- N5 (low): for `IO`, the public `of`/`empty` always take `AsyncImpl` (`AC:133-139`). State in `spikes/atomiccell-seq/README.md` that `k = 1` is the public path only for a non-`Async` `Concurrent[F]`, and that `AtomicCell.concurrent` is the `case _` branch of `of`.
- N6 (low): CI times of `ACSeqK0`/`ACSeqK1` are 26:27 and 25:34 min (run `49426386020`); the registry note gives 20:44 and 20:18 (local). Both are under the 90 min job limit.
- N7 (low, from review 23): `supNoLeak` still uses the per-index status cell. The keyed mode can serve a restatement.
- N8 (low): `hssmoke` still does not see variant 11 (0 of 200) and sees variant 19 in 1 of 200. The kernel battery covers both. A targeted lease-race shape would make the search sensitive.
- N9: confidence 0.85. Kernel facts come from reading the theorem files and from CI on `e5e861c`, not from a build. CI on `6ec2b33` was queued. The Scala and smoke outputs are copied from the logs. The `dispsmoke` numbers were checked by a Python replay of the arithmetic. The nanoda memory result is as reported by the orchestrator, not verified.
