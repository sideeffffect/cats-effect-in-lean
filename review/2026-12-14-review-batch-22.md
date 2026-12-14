# Review batch 22 (2026-12-14): Phase 8 batch 8.2 gate (tracks G and P) and Phase 8 gate

Reviewer: independent agent. It did not write the code. It read the Lean source (fixed twin, proof modules, tactic, generator scripts, Props, registry diff), the six smoke tools of track G, the bug record CE-0141, the raw notes and logs, the wiki and the Scala source at `v3.7.1` (`~/Projects/cats-effect`, read only, HEAD `eb0cc258` not changed). It did not run a build, Lean, a test, sbt, scala-cli or a smoke tool. It ran only read-only commands: `gh run list` on this repository; `gh issue view 3151`, `gh pr view 3165`, `gh api .../commits/d4945c6a71/pulls` on `typelevel/cats-effect`; `git log` in the Cats Effect checkout; `python3 -I` replays of the LCG input and schedule generators of `tools/BracketSmoke/Main.lean` (pure arithmetic, no project code; the replay gives the tool's own printed count 528, so it matches the tool); `python3 scripts/check_wiki.py`; `python3 scripts/check_forbidden.py`.
Reviewed commit: `b0f9695` (`origin/main`). Range: `9bbefc7..b0f9695` (track G: `90758ba`, `567362a`, `0235778`, merged in `20fd139`; track P: `6a3f824`, merged in `b0f9695`).
Rubric: `AGENTS.md` section 5 (MIRROR, PROPERTY, SETTLED, wrong-function test; when unsure, the answer is no); decisions 39, 53, 63, 73–75; review batches 14 and 21.
Abbreviations: `FIB` = `core/shared/src/main/scala/cats/effect/IOFiber.scala`, `Q` = `std/shared/src/main/scala/cats/effect/std/Queue.scala`, `TC` = `kernel-testkit/shared/src/main/scala/cats/effect/kernel/testkit/TestContext.scala`, all at `v3.7.1`.

## Summary

| # | Entry | Status | MIRROR | PROPERTY | SETTLED | Wrong function / fixed twin | Verdict |
|---|---|---|---|---|---|---|---|
| 1 | `core.IO.racePair.loserReported` | refuted (CE-0141) | yes | yes | yes | fixed twin `RacePairReportFixed.all_checks` (kernel, TwinChecks); guard `fixed_noFalseReport` | FAITHFUL |
| 2 | `std.Queue.Synchronous.tryHandoff` | **proven** | yes | yes (narrow; batch 14 N1) | yes | `sync_tryTake_drops`, `sync_tryOffer_false_breaks`, `sync_tryOffer_drops_handoff` (kernel, batch 14) | FAITHFUL |
| 3 | `core.IO.guarantee.finalizerOnce.noPoll` | open | yes | yes (companion) | open | harness `g = 3`; `bodypoll` search | FAITHFUL (statement) |
| 4 | `core.IO.bracket.releaseOnce.noPoll` | open | yes | yes (companion) | open | harness `g = 2`; search has an acquire hole (C2) | FAITHFUL (statement) |
| 5 | `core.SyncIO.runLoop.Error.fatalTwin.nonFatal` | open (note only) | unchanged | unchanged | open | `fatalsmoke` kind `fatal` | FAITHFUL (statement) |
| 6 | `laws.MonadCancelLaws.guaranteeIsGuaranteeCase.IO` | open (note only) | unchanged | unchanged | open | `twinsmoke` finalizer `_ => unit`, 45 of 80 | FAITHFUL (statement) |
| 7 | `core.IO.bracketFull.kernelDefaultTwin.pureUse` | open (note only) | unchanged | unchanged | open | `twinsmoke` out-of-domain `use` that throws, 7 of 80 (N1) | FAITHFUL (statement) |
| 8 | `kernel.Resource.use.releaseOnce` | open (note only) | unchanged | unchanged | open | `ressmoke` use without release, 1,677 of 2,000 | FAITHFUL (statement) |
| 9 | `kernel.Resource.flatMap.releaseOrder` | open (note only) | unchanged | unchanged | open | `ressmoke` FIFO order, 1,000 of 2,000 | FAITHFUL (statement) |
| 10 | `kernel.Resource.eval.preservesCancelable` | open (note only) | unchanged | unchanged | open | `ressmoke` over-masking `Eval`, 187 of 187 | FAITHFUL (statement) |
| 11 | `std.MapRef.seqSpec` | open (note only) | unchanged | unchanged | open | `mrsmoke` `vcode i w`, 4,234 of 5,242 | FAITHFUL (statement) |
| 12 | `std.MapRef.noLostUpdate` | open (note only) | unchanged | unchanged | open | `mrsmoke` variant 150, 51 of 30,000 (weak) | FAITHFUL (statement) |
| 13 | `std.Mutex.lock.seqSpec` | open (note only) | unchanged | unchanged | open | unchanged (battery) | FAITHFUL (statement) |

"Unchanged": the statement, the mirror and the registry `prop` did not change in this range (`git diff 9bbefc7 b0f9695` of `Registry.lean`/`RegistryHeavy.lean` changes only `note` strings, plus `status`/`thm` of entry 2). The verdict of the last review stands; I judged only the new evidence in the notes.

Proven / refuted / open (this batch): 1 / 1 / 11. Counted (FAITHFUL): 13 of 13. HOLLOW: 0.
Review batch 21 conditions C2–C5: all closed (section 1). C1 was closed before (`9bbefc7`).
Audit (`lake exe audit`, reported by the orchestrator; I recounted the `status :=` values in both registries): 116 entries, 4 proven, 19 refuted, 93 open.
New finding (section 4): the LCG generators of 7 smoke tools are weaker than the wiki says. `bracketsmoke` never draws 3 of its 6 acquire programs for `bracket`, and every LCG schedule has a preemption at every fourth choice (only 4 preemption patterns in total).
Blockers: none. Gate batch 8.2: **PASS, on condition C1** (CI). Phase 8 gate: **PASS on conditions C1–C3** (section 7).

---

## 1. Track G: review batch 21 conditions C2–C5

| Condition | Asked | Found | Closed |
|---|---|---|---|
| C2 (a) | #3151: closed 2022-09-24, title, led to `reportUnhandledFiberErrors` (`d4945c6a71`) | Record `maybe_intended` (2), `duplicates.related`: "closed 2022-09-24", title "Allow configuration of unhandled fiber error messages", `d4945c6a71`, PR #3165. Checked: `gh issue view 3151`: `CLOSED 2022-09-24T20:28:25Z`, same title; `gh pr view 3165`: `MERGED` 2022-09-24, "Enabled configurability of unhandled fiber exceptions"; `gh api .../commits/d4945c6a71/pulls`: 3165; `git log -1 d4945c6a71`: 2022-09-24, same title. | yes |
| C2 (b) | `maybe_intended` with `1b503eeda7` and the orphan argument | "Likely", fact (1): `1b503eeda7` (2022-03-03, "Implemented unhandled error reporting for orphan fibers"; checked with `git log -1`); a race loser has a listener. The arguments against stay. Honest. | yes |
| C2 (c) | `files` comment `!callbacks(oc)` | `IOFiber.scala:1099-1103  # if (!callbacks(oc) && runtime.config.reportUnhandledFiberErrors) …`; checked against `FIB:1099`. Also: the `registry:` value is now quoted (valid YAML). | yes |
| C3 | Lean fixed twin with a kernel or TwinChecks check | `Proofs/Phase8/RacePairReportFixed.lean`, in lean_lib `TwinChecks` (`lakefile.lean`) and `scripts/check_twin_checks.sh` (`all_checks`). Judged below. | yes |
| C4 | `latchsmoke` without `v0`; `memosmoke` wrong function | Log `latchsmoke 1500 2000000`: all 11 wrong variants break (smallest: CB v2 5). `memosmoke`: wrong function `get := fa` (namespace 33, as `test/Phase6/MemoizeSmoke.lean`); log: `getsAgree` 5000 of 5000 (only for `fa = newRef`), counter 2 (only for `pure`, `cede-pure`, `sleep-pure`); the tool exits 2 if not detected. | yes |
| C5 | `bodypoll` mode; `*.noPoll` notes; doc comment | Mode `bodypoll` (body pool 1..11 and 14, finalizer pool 1..11); log: 100,000 runs, 528 distinct inputs, 0 violations, 679 harness breaks. Both registry notes say the class excludes every applied `poll`, also in a body, and name `g = 2`, `g = 3`. The doc comment of `Props/Phase8/PollInFinalizer.lean` now says "much smaller" and names the middle class. The `bodypoll` search has the acquire hole of section 4 (C2 of this review). | yes |

### C3 in detail: is `RacePairReportFixed` a faithful fixed twin?

- **Not a hand-written spec.** `tickPFixed = clearDecided ∘ tickP` calls the unchanged mirror step `Sched.tickP`. `clearDecided` only removes, from fibers with no outcome, a slot-0 callback `raceLeft s _`/`raceRight s _` whose `ContState s` holds `.result _`. Nothing else in the state changes.
- **It is the proposed fix.** `possible_fix` form 2 of CE-0141: "clear the loser's callback when the winner completes". The model's `done` (`Step.lean:616-631`) reports only when `cbs.isEmpty` (`FIB:1099`), so after the clearing a failing loser with no `join` callback takes the report branch.
- **Removed part is a no-op in v3.7.1.** Checked: `contCallback` on a `.result _` state returns `x` unchanged (`Step.lean:257`, mirrors `FIB:730-740` "If `state` is 'result', the callback has been already invoked, so no-op"). The only other effect is the trace event `outcomeCb`; `Obs` keeps only `reportFailure` events (`reportsOf`, `Outcomes.lean:92-95`). So the twin differs from v3.7.1 only in the report branch. The wiki claim in `scheduler-model.md` is correct.
- **Timing.** The winner's `done` runs inside one `tickP` micro-step, and `clearDecided` runs after every micro-step, so the loser cannot run between the store and the clearing. Correct.
- **Checks.** `fixed_race` (fixed step reports `E7` on `raceCs`), `v371_race` (same schedule, no report; all schedules: the heavy `raceSet`), `fixed_start` (start side unchanged), `fixed_noFalseReport` (succeeding loser, 93 schedules, no report: guard against "always report"), `fixed_joined` (a joined failed loser can end with no report, race and start). The statement is "can report", so one run on the refuting input is enough for the twin to meet it there. Same scope as the variant 70 twin of CE-0121 (refuting input only).
- **Hygiene.** No recursive `def` (fold over `List.range fuel`), so `tools/ModuleAxioms.lean` sees no `partial` constant. The user code and programs are copied from the heavy module, so this module does not import it (decision 69). Good.

Verdict entry 1: **FAITHFUL**. C2 and C3 of batch 21 are closed.

## 2. Track G: gap search of the 8 entries (honesty)

I read `tools/FatalSmoke`, `TwinSmoke`, `ResSmoke`, `MrSmoke` and the changes to `BracketSmoke` and `MemoSmoke`, and compared every number of the gap table and the registry notes with the log file `raw/project-decisions/2026-12-14-phase8-track-g-logs.md`. All sums agree (`twinsmoke`: 96+393+274 = 763 equal, 4+7+26 = 37 inconclusive, wrong 7+26+12 = 45 of 10+40+30 = 80; pureUse 737/63, wrong 1+3+3 = 7 of 80; `ressmoke`: 1,677 and 1,000 of 2,000, part 3 800/187/13; `mrsmoke`: 25,986 in domain, 4,234 of 5,242, 51 of 30,000; `fatalsmoke`: 220,000 errors, 110,000 fatal codes). Each tool exits 2 if its wrong function is not detected. Logs are now kept in `raw/` (batch 21 N8 done).

- **`fatalsmoke`.** It evaluates, per code, the same Boolean checks that `v371_nonFatal` decides with `decide +kernel`. "The proof term works for each code" is true only through the compiled evaluator (the kernel did not run for those codes). `Err.code : Nat`, so the high range does not wrap. Honest about "not a proof for all codes". Low search value: the code is an opaque label in the mirror. Acceptable.
- **`twinsmoke`.** Exact outcome sets on both sides (`checkEqvP`/`checkNotEqvP`, bound 3000); over the bound = inconclusive, reported (37 and 63 of 800). The law wrong function (`guaranteeCase(fa)(_ => unit)`) is a real broken function: 45 of 80. The pureUse "wrong function" is not a broken `bracketFull`: it is an input outside `PureFn` (a `use` that throws, the CE-0005 input) on the unchanged mirror. It shows that the comparison can see a difference, as the `lawsmoke` check of batch 21. Detection 7 of 80 is weak (N1).
- **`ressmoke`.** Parts 1/2: 242 of 242 inputs, one schedule each; the wrong functions are the kernel wrong functions of `ResourceWrongFunction`. Part 3: only 187 of 1000 samples have a true premise; the table says so. Honest.
- **`mrsmoke`.** `seqSpec`: domain filter per input (4,014 out of domain, reported). `noLostUpdate`: variant 150 is detected in 51 of 30,000 runs; the article says so. The low rate is partly the schedule generator (section 4). Honest, weak.
- **Namespace 33** (`memosmoke`): outside the 150–154 range of decision 74, but the closures are test-only, no module of `CatsEffectInLean/` uses namespace 33, and the owner test file uses the same value. No clash. Accept (N6).

Result: no hit, no new bug record. The bounds and the inconclusive counts are honest. Two statements were not exact: "847 distinct inputs" (`bracketsmoke nopoll`) and "random schedules (`preempt` with probability 1/4)". Section 4.

## 3. Track P: `std.Queue.Synchronous.tryHandoff` proven

### MIRROR

`henv` is the track Q mirror (`Std/QueueConcurrent.lean`, `Synchronous`, reviewed FAITHFUL in batches 13 and 14; `Q:139-148`, `:274-290`, `:347-353`). Track P did not change a model file. Yes.

### PROPERTY and flag (c): the fixed schedule `[]`

- The statement is unchanged since batch 14 (`Props/Phase7/Queue.lean:604-619`). Batch 14 found it FAITHFUL as a statement and accepted the narrow form (N1: one schedule, one partner, no cancel).
- Why one schedule is not "assuming away the interesting case". The promise is conditional: `tryTake` takes the element "if one is available without fiber blocking" (`QueueSource.scala:31-38`); `synchronous` passes an element only when a taker and an offerer meet (`Q:139-148`). The precondition is "the partner already waits". Over all schedules the claim is false for a correct queue: when `tryTake` runs first, `None` is the right answer (the doc comment at `:596-602`; the real library: 998 of 2000 random seeds hand over). So the schedule `[]` encodes the documented precondition. The interesting case (a waiting partner) is exactly the case that the statement covers.
- What it does not cover: other schedules that also meet the precondition (preemptions after the partner registered), several partners, cancel during the hand-off. With one runnable fiber after the registration, a preemption only re-queues it; this is the "single-fiber schedule lemma" that the ranking names for rank 2, and it is not proven. So the proven row is "one scenario, every element", not "every schedule". The registry note and `phase8-proofs.md` say "one fixed schedule"; the headline "proven" must keep this qualifier (N3).
- Answer: PROPERTY yes, as in batch 14, with the stated narrowness.

### SETTLED and flags (a), (b), (d)

- **Theorem type.** `syncHandoff_proven : syncHandoff`, exactly the registered `prop`; registry `status := .proven`, `thm := Proofs.Phase8.SyncHandoff.syncHandoff_proven`. The module is imported by `Registry.lean`, so it is in the default build and in `lake check`.
- **Proof shape (read).** `init : Sched.init counterMaskModel (handoffRoot x) = A0 x` (`kernel_rfl`); 65 (A) and 75 (B) step theorems `runSchedStateP … henv 1 [] (A k x) = A (k+1) x`; `Chain` also proves `halt = none` for every state before the last (`rfl` components); `obs_of_chain` + `run_halted`: every fuel gives `none` or the last state's `obs`; `obs_last` gives summary and `out`; the main theorem finishes with `simp` on `events`. `x` is a free variable in every step, so the result holds for every `Val`. Sound by reading.
- **(a) Generated files.** `SyncHandoffA/B.lean` come from `scripts/sync_handoff/Gen.lean` + `build.py`. The generator is untrusted: it only proposes the states `A k x`. Each step is a kernel-checked equality from `init`, so a wrong state makes the build fail; it cannot make a false theorem. Acceptable. Keep the generator in the repository (it is) and keep the files byte-identical on regeneration (the article claims this; I did not run it).
- **(b) `step_norm`.** `Kernel.whnf` and `Kernel.isDefEq` run only in the tactic, to find the term. The final term (over an abstract `E`, `hAll`, `hLib`, applied to `henv`, `fun _ => rfl`, `henv_callV_lib`) is checked by the kernel when the theorem is added. `kernel_rfl` assigns `Eq.refl a` without an elaborator check; the kernel checks it. `henv_callV_lib` is a theorem (`funext`, `simp`, `rfl`), not an axiom. No forbidden pattern (`check_forbidden.py` exit 0). `set_option Elab.async false` and `maxRecDepth` only change elaboration resources; they are not in the forbidden list and do not weaken the kernel check. Acceptable.
- **(d) GMP and free variables.** The note says the kernel does not use GMP `Nat` arithmetic on a term with a free variable, even when the variable is dead (`List.length ((fun _ => []) x)`). This agrees with my reading of the Lean 4 kernel (`reduce_nat` gives up when the term has free variables), but I did not check the kernel source in this review. The observed costs (14 GB vs 1.5 s) are the evidence; the wiki states them as observations. Correct as written.
- Axioms: the raw note reports `propext`, `Classical.choice`, `Quot.sound`; CI (`lake check`) must confirm (C1).

### Wrong-function test (with care)

- Broken `Synchronous` queues, same statement form, same `runObsP … 3000 [] …` run, kernel-checked in batch 14 (`Proofs/Phase7/QueueBatterySync.lean:94-120`): `tryTake` drops → `some false`; `tryOffer` always `false` (review 13 G1) → `some false`; `tryOffer` drops → `some false`. The mirror gives `some true`. So "always fail `tryOffer`" does **not** satisfy the statement.
- "Never hand over": if the partner then waits forever, the run ends `blocked`/deadlock. `Summary.isResult` is `false` only for `outOfFuel` and `taskLimit` (`Outcomes.lean:87-89`), so a deadlock gives `some o` with a summary that is not `Succeeded`: the claim fails. Caught.
- Escape: a broken queue that never stops (a busy loop) gives `none` for every fuel, and the "run that stops" form holds vacuously. This is the general form of the project's per-run claims; termination is a separate kind of entry. For the mirror, the proof itself shows termination (the chain ends in a halted state for every `x`), and `syncHandoff_satisfiable` (batch 14) is the witness. N2 asks for the one-line corollary.
- Verdict: the wrong-function test passes.

### Real-library check

- `spikes/sync-handoff/HandoffCheck.scala`: an own FIFO executor (`ArrayDeque`, oldest first), the same two programs (root starts fiber 0, then fiber 1, joins both), 225 values plus `null`. FIFO matches schedule `[]` by reading: the root runs until `join`, fiber 0 registers and suspends, then fiber 1 runs the `try*`. Result 225/225 and 225/225, `CHECK OK` on v3.7.1 and `3.7.1-89-de84c01` (copied from the README; I did not run it).
- The note "`TestControl.executeEmbed` without a seed is not FIFO" is correct: `TC:266-267` `apply()` uses `Random.nextLong()`, and `schedule` gives each task a random key (`TC:219`).
- The random-seed result (998 of 2000) does not support the statement and is not meant to; it shows why the statement needs the precondition. The 1002 other runs are not classified (`try*` first vs anything else): N4.
- Supports the proven statement: yes (Phase 8 step 4 is met for this entry).

Verdict entry 2: **FAITHFUL** (proven; narrow scenario).

## 4. New finding: the LCG generators

Seven tools use `next x = (x * 1103515245 + 12345) % 2^31` and take values from the **low bits**: `bracketsmoke`, `latchsmoke`, `memosmoke`, `supsmoke`, `hssmoke`, `ressmoke`, `mrsmoke` (`sched`: `if x % 4 == 0 then preempt else pick ((x / 4) % k)`). For this generator, `x mod 2^k` has period `2^k`, whatever the seed. I replayed the arithmetic in Python (no project code):

1. **Schedules.** `x % 4` runs through 0, 1, 2, 3 with period 4. So every LCG schedule has a preemption at exactly every fourth choice; over 5000 seeds there are only **4 distinct preemption patterns** (the phase). A schedule with no preemption, with one isolated preemption, or with two preemptions whose distance is not a multiple of 4 is never drawn. The picks (`(x / 4) % k`) do vary. The wiki and the tool headers say "`preempt` with probability 1/4"; that is not exact. The wrong functions are still detected, so the searches are not vacuous, but they cover a smaller schedule space than the article says. The weak `mrsmoke` variant 150 rate (51 of 30,000) is a likely symptom.
2. **`bracketsmoke` inputs.** `inp` takes `g = r % 2` and then `a0 = next(r) % 6`. The low bit alternates, so `a0` is always odd when `g = 0`. For `bracket` (`g = 0`) the tool draws only acquires 1 (`cede >> …`), 3 (`canceled`), 5 (`uncancelable(…)`); it **never** draws acquire 0 (`pure(5)`, the most ordinary acquire), 2 (`error(9)`) or 4 (`sleep(2) >> …`). The replay of `bracketsmoke 100000 3000000 bodypoll` gives 528 distinct inputs, the number that the tool printed, so the replay is faithful. For `bracketsmoke 200000 0 nopoll` (batch 8.1) the replay gives **484** distinct inputs drawn, not 847 (847 is the size of the input space). In `bodypoll`, 44 distinct inputs apply a `poll` in the body (of 77 possible).

Effect: no verdict changes (the affected entries are open, and no settled row rests on these searches). But the search evidence of `core.IO.bracket.releaseOnce.noPoll` has a hole (no `pure`/`error`/`sleep` acquire), and the registry notes of both `*.noPoll` entries state "847 distinct inputs" as if drawn. C2 and C3. I corrected the wiki (`phase8-search.md`); the registry notes are Lean files, so the owner corrects them (C2).

`twinsmoke`, `lawsmoke`, `mrsmoke` input draws and `ressmoke` inputs use `(x / 8) % m` (bits 3 and up), which avoids the worst case; `acsmoke` uses a 64-bit LCG with `/ 65536`. `dispsmoke` uses `x % 6`, partly periodic. Not checked further.

## 5. Stale or wrong wiki text (corrected by me)

- `phase8-search.md`, candidate (c): "Fixed twin: argued, not kernel-checked … Reviewer flag" and "`maybe_intended: possible`": stale after C2/C3. Corrected.
- `phase8-search.md`, table and Limits: "847 distinct inputs" → space 847, drawn 484; "924 inputs" → space 924, drawn 528; the LCG limits of section 4 added; pureUse "wrong function" named an out-of-domain input.
- `agent-workflow.md`: review log line for batch 22.

## 6. Metrics

- This batch: 13 rows reviewed, 13 FAITHFUL (1 proven, 1 refuted, 11 open), 0 HOLLOW.
- Phase 8 (batches 21 and 22): 20 distinct rows reviewed, 20 FAITHFUL; 1 proven (`tryHandoff`), 7 refuted (CE-0121 × 3, CE-0130, CE-0140 × 2, CE-0141), 12 open. New bug records in Phase 8: CE-0140 (medium), CE-0141 (low, likely intended); CE-0130 is a doc gap, not a library bug. CE-0142..CE-0159 unused.
- Registry (all phases): 116 entries; 4 proven, 19 refuted, 93 open (recounted). Every entry's latest verdict is FAITHFUL by the Phase 5–7 gate reports and batches 21–22; I did not re-review entries outside this range.
- Difftest: no new difftest run in this range.

## 7. Gate judgment

**Batch 8.2: PASS on condition C1.** No blocker. C2–C5 of batch 21 are closed. The fixed twin of CE-0141 is a real fixed twin. The proof of `tryHandoff` is sound by reading and its statement is the registered one.

**Phase 8 gate: PASS on conditions C1–C3.** All conditions of batches 8.1 (C1–C5) and 8.2 (batch 21 C2–C5) are closed. The Phase 8 gate can pass when C1–C3 of this review are closed and the orchestrator confirms them; no new review is needed for that unless C2 or C3 finds a violation (then the violation is a candidate and needs its own review). Phase 9 needs a separate user decision (`AGENTS.md`).

## Blockers

None.

## Conditions

- **C1** (batch 8.2 gate): CI green on `b0f9695` (run `49358317572`, `pending` at review time; run `49346661062` on `20fd139` was `in_progress`). It must include lean_lib `TwinChecks` with `RacePairReportFixed`, the default build with `SyncHandoff*`, and `lake check` (axioms `propext`, `Classical.choice`, `Quot.sound` only). If a job fails for memory, report it; do not change a gate.
- **C2** (Phase 8 gate, `bracketsmoke`): make `inp` take its values from high bits (for example `(r / 8) % m`, as `Gen.rand` does), so that `g = 0` draws all 6 acquires; rerun `bracketsmoke 200000 <new base> nopoll` and `bracketsmoke 100000 <new base> bodypoll`; record in `raw/` and `phase8-search.md` the distinct inputs drawn per `g` and per acquire and the result. Correct "847 distinct inputs" in both `*.noPoll` registry notes (drawn 484 at base 0) and add the new runs.
- **C3** (Phase 8 gate, schedules): change the preemption draw of `sched` in `bracketsmoke`, `latchsmoke`, `memosmoke`, `supsmoke`, `hssmoke`, `ressmoke`, `mrsmoke` to use bits above bit 2 (for example `(x / 8) % 4 == 0`); rerun each tool once with a new seed at the bound of its last search (or less, with the bound stated); record the result and the `mrsmoke` variant 150 rate. Any violation is a candidate.

## Notes

- N1 (low): `twinsmoke` pureUse "wrong function" is an out-of-domain input on the unchanged mirror, not a broken `bracketFull`; 7 of 80. A broken mirror (for example a `bracketFull` that skips `release` on success) would be a stronger guard.
- N2 (low): add a corollary to `SyncHandoff.lean`: for every `x`, `runObsP … 65 [] (handoffRoot x) = some _` (and 75 for B). It follows from the chain and makes the non-vacuity hold for every `x`, not only for the batch 14 witness `x = 1`.
- N3: count `tryHandoff` as "proven, one scenario (FIFO schedule, one partner, no cancel)" in every metric line, as batch 14 N1 did for the statement.
- N4 (low): classify the 1002 random-seed runs of `HandoffCheck.scala` that do not hand over (`try*` first with `None`/`false` vs other).
- N5 (low): `fatalsmoke` "the proof term works for each code" holds through the compiled evaluator, not a kernel run; say "the decided checks hold".
- N6: `memosmoke` namespace 33: outside decision 74's range, no clash. Accepted.
- N7 (low): the `memosmoke` wrong function breaks `getsAgree` only for `fa = newRef` and `atMostOnce` only for three `fa`; the article says "5000 of 5000" and "counter 2", which is true but only for those `fa`.
- N8: confidence 0.85. Kernel facts come from reading the theorem files, not from a build; CI was not finished; the Scala check output is copied from the README.
