# Review batch 27 (2026-12-15): Phase 8 batch 8.7 gate (tracks N2 and Q2)

Reviewer: independent agent. It did not write the code. It read the diff `a1ad8c7..a1af71d` (`Registry.lean`, `RegistryHeavy.lean`, `CatsEffectInLean.lean`, `lakefile.lean`, `inventory/inventory.csv`), `Props/Phase8/TimeoutUncancelable.lean`, `Proofs/Phase8/TimeoutUncancelable.lean`, `Model/Timeout.lean` (`timeoutToIO`, `call`), `Model/Outcomes.lean:120-130` (`outcomes`), `Proofs/Phase8/QueueDec.lean`, `Proofs/Phase8/QueueChild.lean`, `Std/QueueFactory.lean:85-89` (`famOf`), `Proofs/Phase8/MSymRun.lean` and `SymRun.lean` (header: hypothesis rewriting), `bugs/CE-0143.yaml`, `reproducers/CE-0143/Repro.scala`, `spikes/timeout-uncancelable/Smoke.scala` (main loop), the raw notes of tracks N2 and Q2, the paranoid-heavy-timeouts note, the wiki changes, and the Scala source at `v3.7.1` (`~/Projects/cats-effect`, read only, HEAD `eb0cc258` not changed). It did not run a build, Lean, a test, sbt, scala-cli or a smoke tool. Read-only commands only: `git log`/`git diff`/`git grep`/`git merge-base`; `gh run list`/`gh run view` on this repository; `gh search issues`/`gh search prs`/`gh issue view`/`gh pr view` on `typelevel/cats-effect`; `python3 scripts/check_forbidden.py` (exit 0); `python3 scripts/check_wiki.py`.
Reviewed commit: `a1af71d`. Range: `a1ad8c7..a1af71d` (review 26 follow-up `3e54fb7`; track N2 `cddc912`, merge `dd32be9`; track Q2 `531c0ae`, merges `5a5f48b`, `b9b5ee5`; wiki `a1af71d`).
Rubric: `AGENTS.md` sections 5 and 6 (MIRROR, PROPERTY, SETTLED, wrong-function test; when unsure, the answer is no); decisions 27, 53, 58; review batch 26 (conditions C1–C3).
Abbreviations: `IOS` = `core/shared/src/main/scala/cats/effect/IO.scala`, `FIB` = `core/shared/src/main/scala/cats/effect/IOFiber.scala`, `GT` = `kernel/shared/src/main/scala/cats/effect/kernel/GenTemporal.scala`, `P8` = `CatsEffectInLean/Proofs/Phase8/`.

## Summary

| # | Entry | Status | MIRROR | PROPERTY | SETTLED | Wrong function | Verdict |
|---|---|---|---|---|---|---|---|
| 1 | `core.IO.timeoutTo.uncancelableNoFallback` (new) | refuted (CE-0143) | yes (citation slips, N1) | yes | yes (kernel; bug record; reproducer) | a correct `timeoutTo` meets it (argument; no fixed twin, N3) | FAITHFUL |
| 2 | `core.IO.timeoutTo.uncancelableNoFallback.pos` (new) | open | yes | **no**: an "always error" or "never run the source" `timeoutTo` meets it; no companion | open | **fail** | **HOLLOW** (C2) |
| 3 | `std.Queue.Concurrent.seqSpec` (note) | open | unchanged | unchanged | open | unchanged | last verdict stands (note accurate, N5) |
| 4 | `std.Queue.Async.seqSpec` (note) | open | unchanged | unchanged | open | unchanged | last verdict stands |

"Unchanged": `prop`, `rows`, `status`, `thm` of rows 3–4 did not change (`git diff a1ad8c7..a1af71d -- CatsEffectInLean/Registry.lean`: only `note` text).

This batch: 2 new rows judged: 1 FAITHFUL (refuted), 1 HOLLOW (open). 2 rows with note-only changes keep their last verdict.
Audit (recounted from both registries, `status :=`): 120 entries, 7 proven, 21 refuted, 92 open (`Registry.lean` 106: 2/17/87; `RegistryHeavy.lean` 14: 5/4/5). One new bug record: CE-0143 (no upstream duplicate found).
Blockers: none. Gate batch 8.7: **PASS on conditions C1, C2, C3** (section 6).

---

## 1. Track N2: `core.IO.timeoutTo.uncancelableNoFallback` and CE-0143

### MIRROR

- Root: `IO.ref(0).flatMap(t => IO.uncancelable(k).timeoutTo(d, t.set(1)))`. `timeoutTo` is `Timeout.timeoutToIO` (`Model/Timeout.lean:145`), the mirror of `IOS:850-860`: `Uncancelable` of `poll(racePair(src, IO.sleep(d))).flatMap(sel)`; `Left((oc, f)) => f.cancel *> oc.embed(poll(IO.canceled) *> IO.never)`; `Right((f, _)) => f.cancel *> f.join.flatMap(_.fold(fallback, raiseError, identity))` (`Timeout.call`, `:177-210`). The mirror was reviewed in batches 2, 7, 8 and 10 and did not change in this range. `IO.uncancelable(k)` = `Uncancelable(k)` (`IOS:1712-1713`), `srcIO (.fn k)`. The run loop, `RacePair`, `Sleep` (`d = 0` is `cede`, `FIB:959`, `:979`), `_cancel`, `_join` and `execR` (`FIB:1386-1389`) are the Phase 6 mirrors.
- `HEnv` only fixes the harness closures and the timeout closures to their mirrored code; user code (even ids) stays free. The fallback code is the token handle `Val.ref 0` (decision 58), so user code cannot name the fallback.
- `handleDuration` (`GT:316-323`): the model has only finite `Nat` durations, so only the finite branch exists. Correct for the claim.
- Citation slips (N1): the `timeoutTo` sentence is at `IOS:840`, not `:843`; the kernel twins are at `GT:86` and `GT:121`, not `:85` and `:120`; the bug record's "always wait" citation `IOS:831-832` is `IOS:833-834`. The `timeout` sentence `IOS:807` is correct. The text of every sentence is quoted correctly.
- Answer: **yes**.

### PROPERTY

- Source (c): `IOS:840` "If the source in uncancelable, `fallback` will never be evaluated" and `IOS:807` for `timeout`; the same in `GT:86`, `GT:121`. The sentence has no hedge, unlike `GenSpawn#never` (`GenSpawn.scala:283`, `:292`, "ignoring race conditions between `start` and `cancel`").
- Quantified over every user environment, body function `k` (even id, `constProg`: `_ => body`), every body, every `d`, all fuel and all `pick` lists. Hypotheses: `HEnv` (the library as mirrored), `k % 2 = 0` (user closure), `constProg` (this is `IO.uncancelable(_ => body)`, the shape the sentence is about; a `k` that uses the poll is allowed by the sentence too, so `constProg` narrows the inputs, which is allowed for a refutation), `WellFormed` (decision 27). No hypothesis removes the interesting case.
- `d = 0` as an input: `timeout(0.millis)` is a legal public call; `IO.sleep` of a non-positive duration is `cede` (`FIB:961-979`: `delay.length > 0` else `IO.cede`), so a computed deadline that has passed (zero or negative) gives the same race. It is an edge input of ordinary public API use, not an exotic one. The track also stated the `d > 0` variant, as `AGENTS.md` section 6 asks.
- Answer: **yes**.

### SETTLED

- `timeoutToUncancelableNoFallback_refuted`: `cx_run` (`decide +kernel`, fuel 100, choices `pick 0, 1, 1, 1`) gives `refs = [nat 1]`; the proof applies the property to `wEnv (.pure .unit)`, `k = 2`, `d = 0`, discharges `HEnv` (`w_henv`), `constProg` (`w_even`), `WellFormed` (`w_wf`, with a kernel `decide` for `progOK` of the root), and `outcomes` as `⟨100, _, by decide, cx_run⟩` (all choices are picks). `simp` closes `some (nat 1) = some (nat 0)`. The theorem type is exactly `¬` of the registered `prop`. Sound by reading.
- The run (module doc) matches the Scala source: `racePair` starts both fibers (`FIB:911-950`); the sleep fiber runs `cede` and completes; `f.cancel` on a fiber that has not run sets `canceled` and joins (`FIB:142-195`); `execR` completes it `Canceled` (`FIB:1388-1389`); `oc.fold(fallback, …)` (`IOS:856`).
- Bug record and reproducer: below. Answer: **yes**.

### Wrong-function test (for a refutation)

- The question is whether every implementation breaks the statement. No: a `timeoutTo` that does not race for `d <= 0`, or that waits until the source fiber has started before the timer may cancel it, meets the sentence. The track has no Lean fixed twin (N3). The `d > 0` witness (`pos_run`: token `0`) and `tosmoke` (0 violations in 225,123 runs with `d > 0`) show that the mirror itself meets the claim when the source starts first, so the statement separates "source started" from "source not started", which is the defect.

Verdict entry 1: **FAITHFUL**.

### Bug record CE-0143

| Field | Check |
|---|---|
| `id`, `title`, `kind` (doc-mismatch), `area`, `files`, `functions` | correct, except the citation slips of N1 |
| `summary`, `cause` | correct; agree with the kernel witness and with `FIB:959`, `:979`, `:1386-1389` |
| `priority` low, `likelihood` low | honest: the effect is mild (the masked body does not run at all and is not interrupted; the caller gets the `TimeoutException` or the fallback). It needs `d <= 0` or a source fiber that waits longer than `d` |
| `maybe_intended` "Likely, for the runtime behaviour; the documentation sentence is the defect" | honest. I checked #4488 (closed, completed: "Finalizers not executed when fiber canceled quickly after start") and PR #3123 (closed, "Add `GenConcurrent#forceStart` that guarantees a fiber will start"). The cancel-before-start rule is deliberate; the unhedged "never" is the mismatch |
| `duplicates` | My queries (2026-12-15, `gh search issues --repo typelevel/cats-effect`): "timeout uncancelable", "timeoutTo uncancelable", "timeout zero", "TimeoutException uncancelable", "sleep 0 cede timeout": 0 results; `gh search prs "timeout uncancelable"`: 0; all 22 issues with "timeout" in the title: none matches. Read and unrelated: #3396 ("Timeout on a canceled IO", a self-canceling source waits for the timer), #420 ("Unexpected timeout behaviour", CE2 blocking source), #4489 (http4s connection leaks after PR #4059), #4553 (`timeout` on a `Resource`). #4731 (open) is a different `timeoutTo` defect (fallback runs masked). **No duplicate**; add #3396, #420, #4489 to `queries` (N2) |
| `reproducer` | `TestControl.executeEmbed` with 200 fixed seeds, public API only (`IO.uncancelable`, `timeout`, `timeoutTo`, `TestControl`). Scenarios A (`timeout(0)`), B (`timeoutTo(0)`) and control C (`timeout(1 ms)`). Prints `REPRODUCED CE-0143` only for `A > 0 && B > 0 && C = 0`, and A and B count only runs where the source never ran. Deterministic per seed. Good |
| `output` | v3.7.1 and `series/3.x` (snapshot `de84c01f76`; head `afba151302` has the same three files). I did not run it |
| `lean` | property and theorem names match the registry |

## 2. Track N2: `core.IO.timeoutTo.uncancelableNoFallback.pos` (open)

### MIRROR

- The same statement with `0 < d`. Same mirror. Answer: **yes**.

### PROPERTY

- The conclusion is only "the token is `0`" (the fallback did not run). The rubric's wrong-function test: a broken `timeoutTo` that always raises an error, or one that returns `IO.unit` without running the source, never writes the token, so it meets the theorem on every input. The registry names no companion that rejects these (`core.IO.timeout.noLeak` is about live children, not about the result). Precedent (review 19, `std.AtomicCell.implTwin`): a vacuous wrong function is acceptable only when a companion that rejects it is named. Here none exists.
- The same Scaladoc gives the missing half: "The resulting effect will always wait for the source effect to complete (and to complete its finalizers), and will return the source's outcome over sequencing the `fallback`" (`IOS:833-835`). For an uncancelable source, the correct `timeoutTo` is observationally the source itself. A statement such as "every observation of the root is an observation of `IO.ref(0).flatMap(_ => IO.uncancelable(k))`" (outcome inclusion; it implies token `0`) catches "always error", "never run the source" and "fallback without cancel" (C2).
- Real-time limit (the track's flag; correct): the replay scheduler moves time only when nothing is ready, so for `d > 0` a ready source fiber always runs before the timer fires. The model therefore has the `TestControl` (virtual time) semantics. On the real runtime, a source fiber that waits in a busy pool longer than `d` is canceled before its first run, exactly as for `d = 0` (the bug record's `cause` says so). So a proof of this row would show the claim for virtual time only, not the real-runtime promise. The registry note says this. If the row is ever proven, the proof's note and the wiki must say "virtual time" next to the result, and CE-0143 must stay the record for the real runtime.
- Answer: **no**.

### SETTLED

- Open. `pos_satisfiable` (decision 53) meets all six hypotheses on one input and gives token `0` (kernel). Sound by reading.

### Wrong-function test

- `wrong_breaks` (fallback without `f.cancel *> f.join`) breaks the conclusion on the witness (kernel): good. But "always error" and "never run the source" meet it: **fail**.

Verdict entry 2: **HOLLOW** (statement; open, so no settled claim depends on it). Fix: C2.

## 3. Track Q2: `QueueDec`, `QueueChild`, queue `seqSpec` notes

### Decoder hypotheses (`P8/QueueDec.lean`, light, default target)

- `DecQ o k cap s := Obj.ofId? o = some (.abs k cap s) ∧ famOf o = some .abs`; `DecS` the same for `Synchronous`. These are the two equations of the real decoders `QueueConcurrent.Obj.ofId?` and `QueueFactory.famOf` (`Std/QueueFactory.lean:85-89`: `famOf` matches on `Obj.ofId? o`). No copy of a decoder: `DecQ` names the real functions.
- `decQ_objId k cap s : DecQ (objId k cap s) k cap s` for every `k`, `cap`, `s`: `obj_ofId_objId` unfolds `objId`/`Obj.ofId?`, uses `isLibId_lib`, `WF.cloOfId_libFn`, `ofCloVal_cloVal`, then `cases k <;> rfl`; `famOf_objId` is `famOf_of_abs` (rewrite of the `match` with the equation). `decS_syncObjId` the same. Sound by reading; no forbidden construct (`check_forbidden.py` exit 0).
- So the hypotheses are discharged for the real object id, and a segment over a free `o` with `DecQ o k cap 0` gives the segment for `objId k cap 0` by instantiation. `probe_offer_cap` does exactly that (`offer_room _ .bounded cap (QueueDec.decQ_objId .bounded cap 0) …`). No hidden assumption: the hypotheses are in the theorem types, and `obtain ⟨ho, hf⟩ := hq` only puts them in the context, where `msym_run` rewrites stuck decoder calls with them (`MSymRun.lean:13-14`, `SymRun.lean:42-43`, `:263`). `MSymRun.lean` and `SymRun.lean` did not change in this range.

### Segments (`P8/QueueChild.lean`, heavy)

- Each segment is `MChain {} counterMaskModel (envOfG qG) (cB o rt cbs fs h q n (op :: rest)) (cB o rt cbs fs h' q' n' rest)`. Free: object id `o` (with `DecQ`), kind `k` where the branch allows, `cap`, contents `q`, size field `n` (not tied to `q.length`, so more general than the invariant needs), element `x`, script tail `rest`, resume tag `rt`, callbacks `cbs`, fiber table `fs`, heap `h` except `refs`. The branch is chosen by a hypothesis (`n < cap` or `¬ n < cap`). This matches the claim "free frame, free cap, free contents".
- Fixed parts (correct for the use, and stated here so that the next track does not overread "any frame"): the child entry is `childF` (id 1, continuation `runTerminusK` only, no finalizers, empty mask, `resumeIO = none`); `refs` is exactly `[stQ q n]` (state cell 0, no takers, no offerers). That is the child at a script boundary in the harness.
- The two blocking segments (`offer_full_bounded_blocks`, `take_empty_blocks`) state `∃ T` with 8 fields fixed (`endFiber`, `suspended`, no outcome, `out`, `ready`, `broken`, `fibers`, `id`). `refs`, `deferreds`, `conts`, `handles` and the child's callbacks of `T` are not stated. Enough for "the child suspends and enqueues nothing"; the coupling invariant will need the exact state (N6).
- Theorem statements are kernel-checked by the heavy CI job; I checked by reading that each statement says what the wiki table says. `offer_full_circular` (head dropped, `x` appended, size unchanged) matches `Q:566-575`; `offer_full_dropping` keeps contents and still logs `offered` (`Q:556`). Correct.
- Placement: `QueueChild` has `import Lean` and is in `HeavyProofs` (lakefile) and in `heavyModules` (`RegistryHeavy.lean`), both +1; no default-target module imports it or `MSymRun` (`git grep`). `QueueDec` has no `import Lean`, no `partial`, no recursive `def`; it is imported by `CatsEffectInLean.lean` (default target). Rules met.

### Registry notes

- `std.Queue.Concurrent.seqSpec`: the new text is accurate (decoder equations, `decQ_objId`, probe committed, segment list, missing parts). It answers review 26 N6. One precision (N5): `decQ_objId` holds for every `s`, the segments use `s = 0`.
- `std.Queue.Async.seqSpec`: accurate (`QueueAsync.Obj.ofId?` needs the same equations and ring-buffer segments).
- Both rows stay open; last verdicts stand.

## 4. Wiki text corrected by me

- `wiki/cats-effect/queue-model.md` and `wiki/methodology/phase8-search.md`: citations `IO.scala:843` → `:840`, `GenTemporal.scala:85`/`:120` → `:86`/`:121`; verdicts of review 27 added.
- `wiki/methodology/phase8-proofs.md`: fixed parts of the `QueueChild` frame and the partial end state of the blocking segments; review 27 verdict.
- `wiki/methodology/agent-workflow.md`: review log line for batch 27.

## 5. Review 26 conditions (state at 2026-12-15 12:48 UTC)

| Run | Workflow | Commit | State |
|---|---|---|---|
| `49466830391` | CI | `a1ad8c7` (contains `221ce4d`) | **success** |
| `49537174273` | CI | `3e54fb7` | queued |
| `49541668763` | CI | `dd32be9` | cancelled (superseded) |
| `49542909755` | CI | `a1af71d` | pending |
| `49538334680` | Paranoid (heavy), sharded | `e8dda5d` (branch `track-k2`; contains `221ce4d`, not `a1af71d`) | in progress (heavy module jobs success so far) |

- **C1 closed**: `49466830391` on `a1ad8c7` succeeded; `a1ad8c7` contains `221ce4d` (`git merge-base --is-ancestor`) and adds only docs over it.
- **C2 closed**: `raw/project-decisions/2026-12-15-paranoid-heavy-timeouts.md` records each kernel of `49405971454` (5 of 6 success; con-ron cancelled at the 350 min job limit) and `49453187738` (export cancelled at the 180 min limit; kernels skipped). No kernel rejected a constant. A timeout is not a rejection; the note records the limit and the fix direction (decision 86, sharding, union coverage check). No gate was weakened.
- **C3 open**: no `paranoid-heavy.yml` and no `paranoid.yml` run on `main` at a commit that contains `221ce4d` has finished. Track K2's sharded run is on a branch with a changed workflow; it can close C3 only after that workflow passes review (shards cover every heavy module and constant). Batch 8.7 adds constants that no six-kernel run has seen (`TimeoutUncancelable`, `QueueDec`, `QueueChild`), so the new C3 names `a1af71d`.

## 6. Gate judgment

**Batch 8.7: PASS on conditions C1, C2, C3.** No blocker. CE-0143 is a correct refutation of an unhedged Scaladoc sentence on an edge input of ordinary public API use, with a deterministic public-API reproducer and an honest record; no upstream duplicate. The `.pos` row is HOLLOW as stated (open; no claim depends on it). Track Q2's decoder equations are discharged for the real object id with no copy and no hidden assumption; the segments are stated over free data as claimed; the placement rules hold. No queue row changed status.

## Blockers

None.

## Conditions

- **C1** (batch 8.7 gate): CI green on `a1af71d` (run `49542909755`) or on a later docs-only commit that contains it, with "Lean build and proof checks" (default target with `TimeoutUncancelable` and `QueueDec`), the "Heavy module" job that builds `QueueChild`, and "Heavy proofs audit". If a job fails for memory or time, report it; do not change a gate.
- **C2** (row `core.IO.timeoutTo.uncancelableNoFallback.pos`; before any proof attempt): make the statement reject a wrong `timeoutTo` that always errors or never runs the source. Either strengthen the conclusion with the Scaladoc's "will return the source's outcome" (`IOS:833-835`), for example outcome inclusion in `IO.ref(0).flatMap(_ => IO.uncancelable(k))`, or register such a companion and name it in the note. Add a kernel `wrong_breaks` for "always error". Smoke the new form with `tosmoke` (and the real library under `TestControl`). Keep the "virtual time" limit in the note. Until then the row counts as HOLLOW.
- **C3** (replaces review 26 C3): one `paranoid.yml` run and one `paranoid-heavy.yml` run (the sharded form, after its review) on a commit that contains `a1af71d`; record each kernel's result in `raw/`. A kernel that rejects a constant is a blocker. A timeout or resource failure: record it with the job log line; do not change a gate.

## Notes

- N1 (low): citation slips in `Props/Phase8/TimeoutUncancelable.lean`, the registry note, `bugs/CE-0143.yaml`, the reproducer, `Probe.scala` and the track N2 raw note: `IO.scala:843` → `:840`; `GenTemporal.scala:85` → `:86`, `:120` → `:121`; `promised_by` "IO.scala:800-801, :831-832" → ":800-801, :833-834". The module doc range `IO.scala:825-849` for the `timeoutTo` Scaladoc is `:828-849`. Wiki fixed by me; the rest for the next track.
- N2 (low): add to `duplicates.queries` of CE-0143: the "timeout" title scan (22 issues) and #3396, #420, #4489, #4553 (read, unrelated).
- N3 (low): CE-0143 has no Lean fixed twin. A small one (for example `d = 0` treated as an immediate timeout without starting the source, or a source-started latch) would give the wrong-function test of the refuted row a kernel form, as `ParTraverseFixed` does for CE-0142.
- N4 (low): a deterministic real-runtime reproducer for `d > 0` (a source fiber that waits in the queue longer than `d`, for example behind a fiber that blocks the only worker thread) would show that the defect is not limited to `d = 0`. Optional; the record already says it is not observed.
- N5 (low): `std.Queue.Concurrent.seqSpec` note: say "`decQ_objId` holds for every state cell `s`; the segments use `s = 0`".
- N6 (medium for the queue rows): the blocking segments end in `∃ T` with 8 fields; the coupling invariant needs the full end state (`refs` with the new taker/offerer, `deferreds`, `handles`, `conts`, callbacks). State it as an exact end state, as the non-blocking segments do, when the `Spec` instance starts.
- N7: confidence 0.85. Facts come from reading code, diffs and `gh` output, not from a build. CI on `a1af71d` was pending. Smoke counts, the reproducer output, memory figures and run times are copied from the track notes, not verified.

## Metrics

- This batch: 2 new rows judged: 1 FAITHFUL (refuted: `core.IO.timeoutTo.uncancelableNoFallback`), 1 HOLLOW (open: `core.IO.timeoutTo.uncancelableNoFallback.pos`). 2 queue rows with note-only changes keep their last verdict.
- Phase 8 (reviews 21–27): 27 distinct rows judged: 26 FAITHFUL (4 proven, 9 refuted, 13 open), 1 HOLLOW (open).
- Registry (all phases): 120 entries; 7 proven, 21 refuted, 92 open (recounted).
- Bug records: CE-0143 new (no upstream duplicate; low priority, maybe intended for the runtime part).
- Difftest: no new difftest run. Smoke: `tosmoke` (300,000 runs over 2 seeds), real-library `Smoke.scala` (23,000 runs), `Probe.scala` (42,000 runs).
