# Review batch 23 (2026-12-14): Phase 8 batch 8.3 gate (tracks P2 and R) and Phase 8 gate

Reviewer: independent agent. It did not write the code. It read the Lean source (the two new proof modules, `SingleFiber*.lean`, `SeqEnv.lean`, `SymRun.lean`, the statements in `Props/Phase7/Semaphore.lean` and `Props/Phase7/Supervisor.lean`, the registry diff, `lakefile.lean`), the 7 changed smoke tools and `tools/DispSmoke/Main.lean`, the two Scala checks, the raw notes and logs of tracks P2 and R, the wiki and the Scala source at `v3.7.1` (`~/Projects/cats-effect`, read only, HEAD `eb0cc258` not changed). It did not run a build, Lean, a test, sbt, scala-cli or a smoke tool. It ran only read-only commands: `gh run list`/`gh run view` on this repository; `git log`/`git diff`/`grep` in this repository and in the Cats Effect checkout; `python3 -I` replays of the LCG arithmetic of `tools/DispSmoke/Main.lean` and `tools/HsSmoke/Main.lean` (pure arithmetic, no project code); `python3 scripts/check_wiki.py`; `python3 scripts/check_forbidden.py`.
Reviewed commit: `b559317` (`origin/main`). Range: `b0f9695..b559317` (review 22 and gate records `f5a67b9`, `63f257e`, `1b0e7fd`; track P2: `db374ec`, `6c2f73a`, merged in `c198387`; track R: `4580339`, merged in `b559317`).
Rubric: `AGENTS.md` section 5 (MIRROR, PROPERTY, SETTLED, wrong-function test; when unsure, the answer is no); decisions 53, 63, 69, 76, 77; review batches 15 (statements 9 and 10) and 22.
Abbreviations: `SV` = `std/shared/src/main/scala/cats/effect/std/Supervisor.scala`, `PS` = `CatsEffectInLean/Props/Phase7/Supervisor.lean`, `P8` = `CatsEffectInLean/Proofs/Phase8/`.

## Summary

| # | Entry | Status | MIRROR | PROPERTY | SETTLED | Wrong function | Verdict |
|---|---|---|---|---|---|---|---|
| 1 | `std.Mutex.lock.seqSpec` | **proven** | yes | yes (one fiber, no user code: the registered scope) | yes | never-blocking (reentrant) mutex, lock that never releases, lock that raises: break by reading (N2) | FAITHFUL |
| 2 | `std.Semaphore.seqSpec` | **proven** (heavy) | yes | yes (same scope) | yes | `tryAcquire*` honest drop (kernel, batch 15); semaphore that ignores permits breaks by reading | FAITHFUL |
| 3 | `std.Supervisor.closedNoRun` | open (note) | yes | **no**: false in the model under restart, for a harness reason | open | `add` ignores the close (`closedNoRun_v9`, kernel) | **HOLLOW** (C2) |
| 4 | `core.IO.guarantee.finalizerOnce.noPoll` | open (note) | unchanged | unchanged | open | harness `g = 3` | FAITHFUL (statement) |
| 5 | `core.IO.bracket.releaseOnce.noPoll` | open (note) | unchanged | unchanged | open | harness `g = 2`; acquire hole closed | FAITHFUL (statement) |
| 6 | other rows with track R notes (memoize 2, Resource 3, latch/barrier 12, Supervisor 6, MapRef 2, Hotswap 5) | open (note) | unchanged | unchanged | open | unchanged | FAITHFUL (statement), last verdict stands |

"Unchanged": the statement, the mirror and the registry `prop` did not change in this range (`git diff b0f9695 b559317` of `Registry.lean`/`RegistryHeavy.lean`: only `note` strings, plus `status`/`thm` of entries 1 and 2, and entry 2 moved to `RegistryHeavy.lean`). For row 6 I checked each new note sentence against the track R log.

This batch: 5 named rows judged (rows 1–5), 4 FAITHFUL (2 proven, 2 open), 1 HOLLOW (row 3). Row 6 (30 rows, notes only) keeps its last verdict.
Audit (recounted from both registries, `status :=`): 116 entries, 6 proven, 19 refuted, 91 open. It agrees with the orchestrator.
Review 22 conditions: C1 closed before (CI `49361513070` on `63f257e`). C2 and C3 closed by track R (section 3).
New findings: `std.Supervisor.closedNoRun` is false in the model (section 4); `dispsmoke` has the same low-bit defect as the 7 repaired tools, and it is worse (section 5).
Blockers: none. Gate batch 8.3: **PASS on condition C1** (CI). Phase 8 gate: **PASS on conditions C1–C4** (section 8).

---

## 1. Track P2: `std.Mutex.lock.seqSpec` proven

### MIRROR

The statement uses `seqEnv = Mutex.env seqU` and `mutexSeqRoot` (`Props/Phase7/Semaphore.lean:866-878`): `Mutex.newIO` and `lockUseIO` (the `LockQueue` mirror, reviewed FAITHFUL in batches 13 and 15). Track P2 changed no model file (`git diff --stat`: no file under `Model/` or `Std/`). Yes.

### PROPERTY: is the single-fiber scope a documented property?

- The statement is unchanged since batch 15 (B.2), which found it FAITHFUL as a statement. `M:41-42` documents the nested deadlock; `M:27-28`, `:52-53` the free-lock success.
- One fiber and no user code is the registered scope: the docstring says "one fiber sees a sequential mutex" and the registry `note` says "no user code". It is the sequential success claim (batch 15: "the concurrent claims are statements 1-8"). It does not assume away a case inside that scope: it quantifies over every script of `lock`/`lockNested` and over every `PChoice` schedule (`outcomesP`, every fuel). With one fiber, a schedule can only preempt it; that is the case the lemma covers.
- Answer: yes, as in batch 15. The proven row is narrow: it says nothing about two fibers. Count it as "proven, one fiber, no user code" (N3).

### SETTLED

- **Theorem type.** `mutexSeqSpec_proven : mutexSeqSpec` (`P8/MutexSeqSpec.lean:160`), exactly the registered `prop`. Registry `status := .proven`, `thm := ``Proofs.Phase8.MutexSeq.mutexSeqSpec_proven`. `Registry.lean` imports the module, so the default build and `lake check` cover it.
- **Proof shape (read).** `outcomes_of_good` with `B ops` (`k` leading `lock`s, rest `rest`, any `Deferred` table `ds`, trace `replicate k ev`) and `Q ops` (the conclusion). `hB` does a case split on the head of `rest`: `[]` → `emptySeg` (end `Succeeded(())`), `lock` → `lockSeg` (next boundary, `k + 1`), `lockNested` → `nestedSeg` (end `blocked`), the six Semaphore ops → contradiction with the hypothesis. `mutexSpec_replicate`, `spec_done`, `spec_nested` relate the trace to the spec. Sound by reading.
- **`SingleFiber.outcomes_of_good`** (`P8/SingleFiber.lean:343`). An invariant `Inv` over scheduler states (init, run, ready, term, halted) is preserved by every `tickP` choice (`inv_tick`), so every halted state that `runSchedStateP` reaches satisfies `Q` (`obs_of_inv`). `Step` requires `chkRun` (one fiber with id 0, no cancel, no outcome, empty ready list, no timers, no broken invariant) and holds for all counters; `step_of_Step` covers the auto-yield. This is the single-fiber schedule lemma that review 22 named for rank 2. It is a theorem, so the kernel checks it.
- **Flag: `Term` has no `Param`.** Not a soundness risk. `Term` is used only in `Inv.term`, with the concrete state `x` of one run, and an end family is never resumed (`chkRun` is false at `EndFiber`). `Param` matters only where the next `pick` resumes the fiber (the `ready` case). The lemma is kernel-checked, so a wrong design would fail the build, not give a false theorem.
- **Flag: the decoder copies in `SeqEnv.lean`.** They are **not** a second hand-written model. Each copy has a proof of equality with the mirrored function: `BP.callP_eq : callP BLam.ofId? = Bracket.call` and `MP.callP_eq : callP ML.ofId? = Mutex.call` (`cases l <;> rfl`, so every branch is definitionally equal), `go_succP` and `go_libP` (dispatch with the copies = `Mutex.dispatch.go seqU`), `blam_lib`, `ml_lib` (decoder of a library id = decoder of its closure value), `seqEnv_eq` (`rfl`). Also, the theorem type mentions only `seqEnv`; a wrong copy would make a segment fail to check, not prove a false statement.
- **Flag: `sym_run`.** The 10 `partial def`s are in `SymRun.lean` only (meta code); the proof modules have none (`grep`). The tactic uses `Kernel.whnf`/`Kernel.isDefEq` to find the next state and assigns the goal with `mkExpectedTypeHint`; the kernel checks the whole term when it adds the theorem. It adds no declaration and no axiom. `exponentiation.threshold`, `Elab.async false`, `maxRecDepth`, `maxHeartbeats 0` change only elaboration resources; none is in the forbidden list. `check_forbidden.py` exit 0. Acceptable. `ModuleAxioms` runs only on heavy modules; the default target gets its axiom check from `lake check`, and the `_unsafe_rec` constants of `SymRun` are not export roots there (track P7D note, `raw/project-decisions/2026-11-30-p7d-paranoid-partial-constants.md`).
- Axioms: the raw note reports `propext`, `Classical.choice`, `Quot.sound`. CI must confirm (C1). On `c198387`, the job "Lean build and proof checks" passed (run `49395336366`, 19.7 min).

### Wrong-function test

- A reentrant (never-blocking) mutex: `[lockNested]` ends `Succeeded(())`, the spec says `blocked`. Breaks.
- A `lock` that never releases: `[lock, lock]` blocks at the second `lock`, the spec says `Succeeded(())`. Breaks.
- A `lock` that raises: `Errored` against `Succeeded`. Breaks. A `lock` that always blocks: breaks on `[lock]`.
- Escape: a mutex that never stops (a busy loop) gives no observation, and the claim holds vacuously. This is the general form of the per-run claims (batch 22). For the mirror, the proof itself builds a terminating run for every script, but that is not stated as a theorem; `mutexSeqSpec_satisfiable` gives one script (N1).
- No kernel row breaks statement 10 (batch 15: "wrong functions: none new for this entry"); the breaks above are by reading the statement. N2 asks for one kernel row.
- Verdict: the test passes.

### Real-library check

`spikes/mutex-seq/MutexSeqCheck.scala` (read): the same program shape (`Mutex[IO]`, `traverse_` of `lock.use`/`lock.use(lock.use)`, a record after each op), all 511 scripts of length 0..8; FIFO executor (`ArrayDeque`, one thread; `blocked` = nothing ready and no result), `TestControl.execute` with 4 seeds (`blocked` = no result after `tickAll`), default runtime (`blocked` = timeout of 200 ms, N6). Results copied from the README and the raw note: all pass on v3.7.1 and `3.7.1-89-de84c01`. I did not run it. Supports the proven statement.

Verdict entry 1: **FAITHFUL** (proven; one fiber, no user code).

## 2. Track P2: `std.Semaphore.seqSpec` proven

- **MIRROR.** `semSeqRoot k ops` = `Semaphore.newIO k` then the script of library terms (`sopIO`), reviewed in batch 15 (B.1). No model change. Yes.
- **PROPERTY.** Unchanged since batch 15 (FAITHFUL as a statement). Same scope reasoning as entry 1. Yes.
- **SETTLED.** `semSeqSpec_proven : semSeqSpec` (`P8/SemSeqSpec.lean:240`); `RegistryHeavy.lean` entry with `status := .proven`, `thm := `CatsEffectInLean.Proofs.Phase8.SemSeq.semSeqSpec_proven` (the full-name style of the other heavy entries); the module is in `heavyModules` and in lean_lib `HeavyProofs` (`lakefile.lean`). The boundary family `bndS p rest ds out` has `p` permits and an empty waiter queue (`stateV p []`); `B k ops` says `semSpec k ops = (out.reverse ++ (semSpec p rest).1, (semSpec p rest).2)`. `hB` splits each op and branch: `acq 0`, `acq (m+1)` with `m + 1 ≤ p` (next boundary) or not (`blocked`), `rel 0`, `rel (m+1)`, `tryAcq 0`, `tryAcq (m+1)` both branches, `avail`, `count`, `permit` with `1 ≤ p` or not (`blocked`), `lock`/`lockNested` excluded by the hypothesis. Each case uses `spec_next`/`nextB` or `blockedB`. Sound by reading. The segment hypothesis `m + 1 ≤ p` comes from `by_cases` in `hB`, so it is not an assumption of the theorem.
- CI: on `c198387`, the job "Heavy module (SemSeqSpec)" passed (run `49395336366`, 5:44 min). C1 asks for the same on `b559317`.
- **Wrong-function test.** Kernel: `tryAcquire_honestDrop`, `tryAcquireN_honestDrop` (batch 15). By reading: a semaphore that ignores permits (`acq 2` on `Semaphore(1)` does not block) gives `done` against `blocked`; `tryAcq` always `true` gives `true` against `false` for `n > p`; a constant `available` breaks `[avail]` for two `k`. Same busy-loop escape as entry 1. Passes.
- **Real-library check.** `spikes/sem-seq/SemSeqCheck.scala`: 5655 runs (k in 0..2, scripts of length 0..3 over 12 ops); FIFO, `TestControl` 2 seeds, default runtime; all pass on v3.7.1 and `3.7.1-89-de84c01` (copied from the README). Supports the statement.

Verdict entry 2: **FAITHFUL** (proven; one fiber, no user code).

### Flag: heavy placement

- `MutexSeqSpec.lean` (about 3 min, 2.0 GB) in the default target; `SemSeqSpec.lean` (4:40 min, 2.5 GB) in `HeavyProofs`. Decision 69 puts a module over about 5 min in a heavy library. Both placements follow the rule.
- The notes say "the main CI job is close to its 60 min limit". Recent runs do not show this: "Lean build and proof checks" took 15.6 min on `1b0e7fd` (run `49382781162`) and 19.7 min on `c198387` (run `49395336366`, with `MutexSeqSpec`). Not a defect; the claim is stale (N4).

## 3. Track R: review 22 conditions C2 and C3

| Condition | Asked | Found | Closed |
|---|---|---|---|
| C2 | `bracketsmoke` `inp` from high bits; reruns `nopoll` and `bodypoll`; drawn inputs per `g` and acquire; correct "847 distinct inputs" in both `*.noPoll` notes | `inp` reads `(r / 65536) % m` for `g`, acquire, `x`, `y`, with `next` between draws (`tools/BracketSmoke/Main.lean:111-120`). Log: `200000 11000000 nopoll`: 847/847, 121 per acquire, 0 violations; `100000 11500000 bodypoll`: 924/924, 77/77 body polls, 0 violations; wider `1000000 12000000 nopoll`: 0 violations. The tool exits 3 if an acquire is never drawn. Both notes now say "drew 484 of the 847" for batch 8.1 and give the new runs. | yes |
| C3 | `sched` from bits above bit 2 in 7 tools; one rerun each; `mrsmoke` variant 150 rate | All 7 tools: `preempt` when `(x / 65536) % 4 == 0`, `pick ((x / 262144) % k)`. Each prints `schedCheck 5000` and exits 3 below 500 patterns or with no preemption-free seed. Logs: 1278–1382 patterns, 145–184 seeds with no preemption (about 158 expected). Reruns: all 7 tools, new bases. Variant 150: 625 of 30,000 (old 51), 1,352 of 60,000. | yes |

Checks of the tool code:

- **`latchsmoke`, `supsmoke` inputs** (same defect class, found by track R): every value reads `x / 65536` with `next` between draws (`tools/LatchSmoke/Main.lean:81-101`, `tools/SupSmoke/Main.lean:82-101`). Correct.
- **`latchsmoke` at 15,000 with wrong functions, not 30,000.** Accepted. The wrong functions are a sensitivity check, and every one breaks at 15,000 (smallest: CB `v2` 51). The v3.7.1 search ran at 30,000 (`latchsmoke 30000 12000000 v0`: 0 violations, 0 hypothesis failures), the bound of batch 8.1.
- **`hssmoke` variants 11 and 19.** The smoke never detects them: 0 of 200 for `leaseSafe` with the new schedules (variant 11 only shows CE-0100 runs), 0 and 1 of 200 with the old ones. The 20-run battery exits 1 (MISSED); the `v0` mode does not run the battery. The kernel battery breaks both (`Proofs/Phase7/HotswapBattery.lean:142-143`, `leaseSafe_v11`, `leaseSafe_v19`), so the statement is not hollow. But the smoke search of `std.Hotswap.leaseSafe` cannot see a missing lock in `get`/`getOpt`. The registry notes and `phase8-search.md` say this. Honest. N5.
- **`hssmoke` input draw.** It reads `x / 16` (bits 4 and up) into 64 values. I replayed it: `progs.size = 8`, so each user program uses bits 4–6, and the 9 user programs of an input are a function of `x0 mod 128`. Over 3000 inputs there are only **128 distinct 9-tuples** of user programs. Pairs of programs are almost all drawn (64, 64, 64 and 56 of 64 for the pairs I checked); ops and counts that use `% 3` vary freely. Weak, not a hole. N5.
- **`ressmoke`, `mrsmoke` inputs** read `x / 8`; the tools print coverage (`ressmoke`: 242 of 242). Not checked further.

## 4. KEY QUESTION: `std.Supervisor.closedNoRun` under restart

### Does the registered Lean property count per child index?

Yes. `supClosedNoRunV` (`PS:386-394`) quantifies over `r : Bool` (both `checkRestart = None` and `Some(_ => true)`) and states, for every `fuel`, `cs` and `j`:
`rejected (run …) j = 1 → runs (run …) j = 0`.
`rejected s j` reads cell 3 at index `j` and `runs s j` reads cell 1 at index `j` (`natIn`). `HLam.flag j` sets cell 3 index `j` after any `supervise(child j)` that raised `IllegalStateException`; `HLam.enter j` adds 1 to cell 1 index `j` at every start of child `j`'s user code (`HLam.call`). The cells identify a child by its index, not by the `supervise` call.

### Is the smoke violation a violation of this exact property?

Yes. `supsmoke` imports `Props.Phase7.Supervisor` and uses its `env`, `prog`, `rejected` and `runs` (`bad2 k s = (List.range k).any (fun j => rejected s j == 1 && runs s j != 0)`) on the states of `Sched.tickP` with `r` drawn true in about 1 of 4 inputs. The hypotheses are evaluated: `IsOrder` (identity or reverse), `cv ≤ 1`, `AllWF` by `WF.progOK` (0 failures). So the 13 runs are 13 counterexamples to part 1 of the registered `prop` in the model (by the compiled evaluator; no kernel witness yet).

### Is it a library bug?

No. `SV:194-221`: under `checkRestart`, `action` restarts the fiber with `fa` again, so the whole `fa` runs again. In the harness, `fa` of child 0 is `childIO s 0`, which ends with `cKids` = `supervise(child j)` for its children. In the 13 runs (log), every violating child `j` has `ps[j] = 1` and child 0 has `runs ≥ 2`. Trace of seed 11000055: the first `supervise(child 2)` is accepted and child 2 starts (`runs 2 = 1`); child 0 restarts; its second `supervise(child 2)` runs after the close and raises (`rejected 2 = 1`). The call that raised started nothing. Cats Effect keeps `SV:97-98` ("Trying to start an effect with this method on an already finalized supervisor results in an error"). Seed 11001911 also shows that `runs j` counts the restarts of child `j` itself (8 starts, 8 finalizer runs).

### Verdict

The registered property is false in the model for a reason in the harness. So PROPERTY is **no**: the statement does not state the promised behavior in the restart case. Verdict: **HOLLOW** until restated (condition C2). It must **not** be refuted: a `_refuted` theorem means a library bug by the project rules, and track R decision R1 (no bug record, no `_refuted` theorem, status `open`) is correct.

What the restatement must keep: both values of `r`, all schedules, all user programs; part 2 unchanged. What it must change: identity per `supervise` call. Track R's own analysis shows that the weaker form "after the first rejected call, no later call starts" is not enough (an accepted call can start late), so the flag and the start count need a key per call (for example, `src s j n` with `n` a call counter kept in a harness cell, and cells indexed by `(j, n)`; the claim `rejected (j, n) = 1 → runs (j, n) = 0`). Restarts of an accepted call count under the same key.

Wiki check: `supervisor-model.md` says "The restart path is private (`Dispatcher` only)". Correct: `SV:131-133` `private[std] def apply(… checkRestart …)`; `Dispatcher.scala:254` uses `checkRestart = always`.

N7: `supNoLeak` (statement 1) also allows `r = true` and uses the per-index status cell 0. Two incarnations or two accepted calls of child `j` share one cell, so a leaked fiber can be hidden when another one writes status 2 or 3 later. I found no false case (0 violations in 6000 runs), but the statement is weaker than it reads. Consider the same per-call key.

## 5. New finding: `dispsmoke` has the low-bit defect, worse

Review 22 said "`dispsmoke` uses `x % 6`, partly periodic. Not checked further." Track R did not change it (not one of the 7 tools of C3). I replayed `tools/DispSmoke/Main.lean` (`python3 -I`, arithmetic only):

1. **Inputs (`mk`).** The parity of the LCG state flips at every step (`a` and `c` are odd). `par = x0 % 2 == 0`, then `aw = x1 % 2 == 0`, so **`aw = !par` in every input**: a parallel dispatcher with `await = true` and a sequential one with `await = false` are never drawn. `n = 1 + x2 % 2` when `par`: `x2` has the parity of `x0`, so **`n = 1` in every input**; the parallel dispatcher with 2 workers is never drawn. Over 20,000 seeds: `(par, aw)` only `(true, false)` and `(false, true)`; `n` only 1.
2. **Schedules (`sched`).** `preempt` when `x % 6 == 0` needs an even `x`, and the parity alternates. So in one schedule every preemption has the same index parity: two preemptions in a row never happen. Over 5000 seeds there are 127 preemption patterns of the first 12 choices (4096 possible).

Effect: the Phase 8 search evidence of the 6 open `std.Dispatcher.*` entries (`phase8-search.md`: 1000 runs, "0 violations of the open entries") covers half of the `(par, aw)` space and no 2-worker dispatcher. No verdict changes (the 6 entries are open, and no settled row rests on `dispsmoke`; the 2 refuted entries have kernel witnesses). Condition C3. I added a short factual note to `phase8-search.md`.

## 6. Stale or wrong wiki text (corrected by me)

- `phase8-search.md`, Limits: the `dispsmoke` defect of section 5 (a fact; the fix belongs to the owner).
- `supervisor-model.md`: one line with this review's verdict (the registered `prop` uses the same per-index cells; HOLLOW until restated).
- `agent-workflow.md`: review log line for batch 23.

## 7. Metrics

- This batch: 5 named rows judged: 4 FAITHFUL (2 proven, 2 open), 1 HOLLOW (`std.Supervisor.closedNoRun`). 30 rows with note-only changes keep their last verdict.
- Phase 8 (reviews 21–23): 22 distinct rows judged; 21 FAITHFUL, 1 HOLLOW. FAITHFUL: 3 proven (`tryHandoff` one scenario; `Mutex.lock.seqSpec` and `Semaphore.seqSpec`, one fiber), 7 refuted, 11 open. No new bug record in batch 8.3 (CE-0142..CE-0159 unused).
- Registry (all phases): 116 entries; 6 proven, 19 refuted, 91 open (recounted). Counted FAITHFUL: 115 of 116 (every other entry's latest verdict is FAITHFUL by the Phase 5–7 gate reports and reviews 21–22; I did not re-review entries outside this range).
- Difftest: no new difftest run in this range.

## 8. Gate judgment

**Batch 8.3: PASS on condition C1.** No blocker. The two proofs are sound by reading, their theorem types are the registered statements, the decoder copies are proven equal, and the real library meets both statements. C2 and C3 of review 22 are closed. Track R handled the `closedNoRun` hits correctly (no bug record, no refutation).

**Phase 8 gate: PASS on conditions C1–C4.** Review 22 C1–C3 are closed (C1 earlier, C2 and C3 in section 3). The gate can pass when C1–C4 of this review are closed and the orchestrator confirms them. No new review is needed for that, with one exception: the restated `closedNoRun` row counts as FAITHFUL only after the next review batch judges the new statement; until then it counts as HOLLOW in every metric line. Any violation found under C3 is a candidate and needs its own review. Phase 9 needs a separate user decision (`AGENTS.md`).

## Blockers

None.

## Conditions

- **C1** (batch 8.3 gate and Phase 8 gate): CI green on `b559317` (run `49402405022`, `pending` at review time) or on a later docs-only commit that contains it. It must include "Lean build and proof checks" (default target with `MutexSeqSpec`, `lake check`, axioms `propext`, `Classical.choice`, `Quot.sound` only) and "Heavy module (SemSeqSpec)". If a job fails for memory or time, report it; do not change a gate.
- **C2** (Phase 8 gate, `std.Supervisor.closedNoRun`): restate part 1 with identity per `supervise` call (section 4), for both values of `r` and all schedules; part 2 unchanged. Keep status `open`; no `_refuted` theorem and no bug record for the old form. Show: (a) `closedNoRun_v9` (or its new form) still breaks the new statement (kernel); (b) a satisfiability witness; (c) `supsmoke 6000 11000000 v0` on the new statement: 0 violations, with the 13 old seeds among the runs; (d) the registry note keeps the history (old form false under restart, reason). Submit the new statement to the next review batch.
- **C3** (Phase 8 gate, `dispsmoke`): take every input value and the preemption draw of `dispsmoke` from high bits, as track R did; add a printed coverage check (the `(par, aw, n)` combinations and `schedCheck`) that exits non-zero when a combination is never drawn; rerun `dispsmoke 1000 <new base>` (the bound of the batch 8.1 search) on v3.7.1 and the fixed twins 31/32; record the result in `raw/` and `phase8-search.md`. Any violation of an open entry is a candidate.
- **C4** (Phase 8 gate, independent kernels): run the workflow "Paranoid kernel check" (`paranoid.yml`) and "Paranoid kernel check (heavy proofs)" (`paranoid-heavy.yml`) by `workflow_dispatch` on a commit that contains `b559317`; record the run ids and results in `raw/`. The last scheduled default run (`49373652540` on `63f257e`) failed with "The hosted runner lost communication with the server" after 67 min, before the new proof modules. A kernel that rejects a constant is a blocker. A runner failure for resources is not a blocker of this gate: record it, and do not change the workflow or the gate to make it pass.

## Notes

- N1 (low): add a corollary per proven `seqSpec`: for every script (and `k`), some observation exists (`∃ o, outcomesP … o`). The proof builds the run; the corollary makes the non-vacuity hold for every script, not only for the batch 15 witness.
- N2 (low): add one kernel wrong-function row for statement 10, for example a reentrant `lock` (the nested `lock.use` succeeds) on `[lockNested]`. Today the breaks of statement 10 are by reading only.
- N3: count both P2 rows as "proven, one fiber, no user code" in every metric line, as N3 of batch 22 did for `tryHandoff`.
- N4 (low): the claim "the main CI job is close to its 60 min limit" does not match runs `49382781162` (15.6 min) and `49395336366` (19.7 min). Correct it or give the run that shows it.
- N5 (low): `hssmoke` cannot see variants 11 and 19 (no lock in `get`/`getOpt`); the kernel battery covers them. Its user programs come from bits 4–6 (128 distinct 9-tuples). A targeted lease-race shape (as the latch race shapes) and a high-bit draw would make the search sensitive.
- N6 (low): the default-runtime part of both Scala checks takes a 200 ms timeout as "blocked". Acceptable with the FIFO and `TestControl` parts; state it in the READMEs.
- N7 (low): `supNoLeak` with `r = true` uses a per-index status cell shared by incarnations and calls (section 4). No false case found.
- N8: confidence 0.85. Kernel facts come from reading the theorem files, not from a build. CI on `b559317` was pending. The Scala and smoke outputs are copied from the logs. The `dispsmoke` and `hssmoke` findings come from Python replays of the tool arithmetic, not from the tools.
