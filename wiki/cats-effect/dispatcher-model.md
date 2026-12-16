# Dispatcher model, CE-0090, CE-0091 and CE-0147, futureHoldsResult

> Sources: Cats Effect v3.7.1 (`std/shared/src/main/scala/cats/effect/std/Dispatcher.scala`, `Supervisor.scala`, `UnsafeUnbounded.scala`, `kernel/.../Resource.scala:156-208`, `:826-920`, `core/.../IO.scala`, `tests/shared/src/test/scala/cats/effect/std/DispatcherSuite.scala`); cats-core 2.13.0; read-only `gh` searches; own Lean, difftest, smoke and scala-cli runs, 2026-11-25
> Raw: [Review batch 33 notes](../../raw/project-decisions/2026-12-16-review-batch-33-notes.md), [Phase 8 track N8 notes](../../raw/project-decisions/2026-12-16-phase8-track-n8-notes.md), [Review batch 32 notes](../../raw/project-decisions/2026-12-16-review-batch-32-notes.md), [Track P7D notes (part 1)](../../raw/cats-effect/2026-11-25-track-p7d-dispatcher-notes.md); [Track P7D mirror notes (part 2)](../../raw/cats-effect/2026-11-25-track-p7d-mirror-notes.md); [Cpus shim](../../raw/cats-effect/2026-11-25-track-p7d-cpus-shim.md); [Identity-hash order](../../raw/cats-effect/2026-11-25-track-p7d-identity-hash.md); [Review 16 B1 fix](../../raw/cats-effect/2026-11-25-track-p7d-review16-b1.md); [Review 17 B2 fix](../../raw/cats-effect/2026-11-25-track-p7d-review17-b2.md); [Track N7 notes](../../raw/project-decisions/2026-12-16-phase8-track-n7-notes.md)

## Overview

Phase 7 batch 7.2, track P7D (decision 66: after track V's `Supervisor`). Mirror of `std.Dispatcher` (`parallel`, `sequential`, `await = true/false`) on track V's `Std/Supervisor.lean`; difftest ops; eight statements: two **refuted** (CE-0090, CE-0091, heavy registry), six `open`; kernel-checked witnesses, wrong-function battery and fixed twins; smoke test. Codec namespaces 90 (closures), 91 (descriptors), 92 (harness).

## Structure (v3.7.1)

- `impl(parallel, await, cancelable)` (:246-381), acquire order: outer `Supervisor(await, checkRestart = always)`, `terminationLatch`, `doneR` (`termination`), the executor (`parallel`: `Supervisor(await)`; `sequential`: in place), the workers (each `Supervisor(false)` + `Resource.make(new Worker)(offer PoisonPill)`), then `launchAll`. Release: the reverse.
- Submission (`unsafeToFutureCancelable`, :288-372) is impure: check `doneR`, `stateR = Unstarted(promisory)`, pick a worker (`ThreadLocalRandom.nextInt(Cpus)`), `unsafeOffer` a registration. Cancel: `Unstarted → CancelRequested(latch)`, `Running(cancel) → Finalizer` registration, `CancelRequested → latch`, `Completed → Future.unit`.
- Worker loop (:411-470): `take`; `Primary` runs the executor (or completes a `CancelRequested` latch); `Finalizer` supervises the cancel; `PoisonPill` stops the worker for good.
- `sequentialCancelable` / `Executor.sequential` are `private[std]` (tests only): excluded.

## Mirror (`Std/Dispatcher.lean`)

- `Resource#fold` makes `IO` nodes only at `Eval` and `Allocate`, so `impl(...).use(f)` is a nesting of `Supervisor.useIO` (track V; its `use` function is "the rest of the fold") and `bracketFull`s for the `Resource.make`s; exact terms for `ifM`, `>>`, `*>`, `<*`, `voidError`, `redeemWith`, `IO.defer`, `cont` (raw part 2).
- Impure calls are one `IO.delay` thunk each (`submitIO`, `cancelIO`): one atomic step of the caller thread, as in the Scala difftest. `Promise` = a cell `pair forget result`; `unsafeRunAndForget`'s `onComplete` reports a failure at once (`UserEffect.report`).
- Worker choice = input list `cs`; `n` workers. Supervisor map order = input `ho`.
- Variants (not Cats Effect code): battery 1-16, 18-20; fixed twins 30 (CE-0090: `doneR` before the pill), 31 (CE-0091: the Worker finalizer waits until the worker took the pill), 32 = 30 + 31, 33 (CE-0147: `promisory` fails the promise on cancel).

## Difftest

Ops `dUse`, `dSubmit`, `dForget`, `dCancel`, `dPoll` ([format](../methodology/difftest-program-format.md)); `Cpus` = 1 by `DispatcherShim` (a JVM flag `-XX:ActiveProcessorCount=1`, used for the first 114,000 cases, also moved the identity-hash order of a track V case in the self-test); template `tpl_disp` (own RNG `p_disp`; at most 3 accepted submissions and 2 cancels per scenario: Lean replay cost of the map orders, k!, not an agreement limit). Fixed cases `track_p7d_dispatcher.jsonl`: 68, all agree (the name sorts after `supervisor.jsonl`: `CasesSuite` runs all files in one JVM, and the identity-hash sequence would change track V's expected schedules). Random run (`opcount.py --seeds 91 92 93`, cases 0-36,000 each, `--boost tpl_disp=12`): see "Results".

## Properties (`Props/Phase7/Dispatcher.lean`)

Harness: `Dispatcher.use(d => body)`; the body submits tasks (mode `unsafeToFutureCancelable` or `unsafeRunAndForget`), cancels some, starts a fiber that submits more (concurrent submitter), runs a user program; after `use` the root submits the `late` tasks. Task `j` = `uncancelable(poll => enter(j) *> poll(ws[j].attempt).onCancel(fin(j)) *> mark(j, 2))`. All user programs, worker choices, `PChoice` schedules, map orders.

| Entry | Claim | Status |
|---|---|---|
| `std.Dispatcher.runsOnce` | each effect starts at most once, finalizer at most once (every state) | open |
| `std.Dispatcher.awaitDrains` | `await = true`, pure body submissions: done `Succeeded(())`, every effect ran | **refuted (CE-0091)** |
| `std.Dispatcher.noLostSubmission` | `await = true`, body + concurrent submitter (joined by the root): done ⇒ every accepted submission ran | **refuted (CE-0090)** |
| `std.Dispatcher.closedRejects` | a rejected submission never runs; late submissions throw | open |
| `std.Dispatcher.seqFifo` | `sequential`: start order increasing, one at a time (every state) | open |
| `std.Dispatcher.cancels` | `await = false`, sleeping effects: none finishes its sleep | open |
| `std.Dispatcher.noDeadlock` | pure effects, any cancels: never blocked | open |
| `std.Dispatcher.cancelStops` | `parallel`: a cancel after the start cancels (status 3) | open |

## Kernel runs and battery (`Proofs/Phase7/DispatcherBattery.lean`, heavy, decision 55)

34 runs (`Proofs/Phase7/DispatcherRuns/R*.lean`, generated by `tools/DispRuns/gen.py`), each checked in chunks from literal states ([kernel evaluation](../lean/kernel-evaluation.md), "Long runs in chunks"): first chunk about 2 min and 5.2-6.0 GB, later chunks ≤ 2 GB.

| Operation | raises | hangs | drops | doubles |
|---|---|---|---|---|
| `unsafeToFutureCancelable` (`unsafeToFuture`, `unsafeRunCancelable`) | `awaitDrains` (v1) | `noDeadlock` (v2) | `awaitDrains` (v3) | `runsOnce` (v4) |
| `unsafeRunAndForget` | `awaitDrains` (v9) | `noDeadlock` (v10) | `awaitDrains` (v11) | `runsOnce` (v12) |
| cancel action | `cancelStops` (v5) | `noDeadlock` (v6) | `cancelStops` (v7) | not observable: idempotent (a second cancel returns the same latch or cancels an ended fiber) |
| `Dispatcher.parallel` | `awaitDrains` (v13, on schedule `sched 14 300` where v3.7.1 meets it) | `noDeadlock` (v14) | `closedRejects` (v15: no pill, no `doneR`) | not applicable (a second allocation is unreachable) |
| `Dispatcher.sequential` | `awaitDrains` (v13) | `noDeadlock` (v14) | `noDeadlock` (v15) | not applicable |

Other wrong functions: v16 (ignores `await`) → `awaitDrains`; v18 (`sequential` overlaps) → `seqFifo`; v19 (no closed check) → `closedRejects`; v20 (always awaits) → `cancels`. Satisfiability witnesses (`*_sat`) for all eight hypothesis sets.

## CE-0090 and CE-0091

- **CE-0090** (found by reading): the workers stop at the pill, but `doneR` is set only after the executor release; a submission in that window is accepted and lost. Lean: `dispNoLostSubmission_refuted` from the kernel fact `ce0090_accepted_never_run` (run R32, `sched 18 300`: the concurrent submission returned, did not throw, its effect never started); twin 32 meets the statement on the same input and schedule (R33: the submission throws).
- **CE-0091** (found by a generated difftest case where both sides agreed): an effect submitted before the scope exits but not yet taken is dropped by `parallel(await = true)`; the worker calls `supervise` on the closed executor `Supervisor` and dies with `IllegalStateException: supervisor already shutdown`. The issue #3506 shape (closed as fixed in 3.4.9; the current test waits for the start). `sequential` drains. Lean: `dispAwaitDrains_refuted` (R15, FIFO); twin 31 (R16). Reproduced on v3.7.1, series/3.x, series/3.7.x.
- The upstream test "reject new tasks while shutting down" cannot fail (`yield fail("fail")`).
- Known, not bugs: a self-canceled effect never completes its `Future` (#2448); `sequential` cannot cancel queued work (#4069). Track P7D also put the external cancel under #2448; track N7 corrects this (next section).

## CE-0147 (Phase 8 batch 8.12, track N7)

- `unsafeToFutureCancelable`: after the cancel action of a started (or queued) effect, the result `Future` stays pending for ever. `promisory` (:300-321) completes the promise only in `redeemWith` (:317-319); a cancel ends `poll` with `Canceled`. The twin `IO#unsafeToFutureCancelable` (`IO.scala:1092-1102`) fails its `Future` with `CancellationException`.
- Issue #2448 names only the self-cancel case (point 3); no upstream issue names the external cancel. Track P7D had put both under #2448 (raw part 1, "Other observations"). `DispatcherSuite` never reads the result `Future` after a cancel.
- Lean: `Props/Phase8/DispatcherFuture.lean` (`futFailed`, `dispCanceledFutureFails`, harness `cancelInp`); `Proofs/Phase8/DispatcherFuture.lean` (heavy): refuted on R29 (FIFO, 389 micro-steps: root `Succeeded`, status 3, promise `pair false none`). Fixed twin **33** (`E.promF`, `DL.promBodyF`: `onCancel` fails the promise with `cancelExErr`, code 9000005): run R35 (393 micro-steps), the promise holds the failure. Wrong functions 5 and 7 (R30, R31) complete it with success.
- Reproducer `reproducers/CE-0147`: `parallel(await = false)` and `(await = true)`, external cancel: pending; self-cancel: pending; twin: `Failure(CancellationException)`. Raw: [track N7 notes](../../raw/project-decisions/2026-12-16-phase8-track-n7-notes.md).
- Review batch 32 ([review](../../review/2026-12-16-review-batch-32.md)): FAITHFUL (refuted). Variant 0 unchanged (new tags only; `innerEff` picks `E.promF` only for `v = 33`). The statement asks for a failed `Future`; R29 also refutes the weaker "completed" form, so the refutation does not rest on statement 8 (`cancelStops`, open). Limits: twin 33 fixes only the `Running` path; the `Unstarted` path (`DP:343-349`, `:453-454`) is claimed by reading only; no statement checks the `Future` value on success (a variant that always fails the promise meets this one).

## Track N8 (Phase 8 batch 8.13): `futureHoldsResult`, CE-0147 (D)

- Review 32 N3: new open row `std.Dispatcher.futureHoldsResult` (`Props/Phase8/DispatcherValue.lean`). A value task (namespace 163) records the result `r` of its user program and returns it; with no cancel and `await = true`, when the root is done every result promise of a task with a recorded `r` holds `r`. All programs (value, error, self-cancel, sleep), both kinds, all `PChoice` schedules.
- New wrong functions in `Std/Dispatcher.lean`: variant **34** (the promise always fails, `battErr`) and **35** (it always holds `()`): `E.promW`, `DL.promBodyW`, `DL.redeemW` (tags 59, 60; effNs tag 17). Variant 0 is unchanged.
- Kernel runs `Proofs/Phase8/DispatcherValueRuns/R01-R04` (`tools/DispRuns/gen.py --value`, `DumpV.lean`): witnesses for sequential (R01: `Right(7)`, `Left(e7)`) and parallel (R04, `sched 14`); `futureValue_v34`, `futureValue_v35` refute the variants (R02, R03).
- With the FIFO schedule a parallel dispatcher closes before the task starts (CE-0091), so a parallel witness needs a mixed schedule.
- Review 32 N2: reproducer scenario (D) runs the `Unstarted` cancel path on the real library (sequential, the second effect canceled while the first runs): `CancelRequested` (`DP:343-349`), the worker skips the task (`:453-454`), the result `Future` stays pending; v3.7.1, series/3.x, series/3.7.x. The Lean runs still cover only the `Running` path.

Review batch 33 ([review](../../review/2026-12-16-review-batch-33.md)): `futureHoldsResult` FAITHFUL (statement, open). Variant 0 unchanged (new tags 17, 59, 60; `innerEff` picks `E.promW` only for `v = 34, 35`). `futureValue_v34`, `futureValue_v35` are exact negations of the variant statements. The statement claims nothing for tasks that never record a result, so a Dispatcher that never runs a task meets it; `std.Dispatcher.runsOnce` covers execution (N4). Scenario (D) of CE-0147 fits the code.

## Review batch 16 (2026-11-25)

[Review](../../review/2026-11-25-review-batch-16.md). **B1 (HOLLOW, fixed):** the first `noLostSubmission` let the root end without joining the fiber that submits concurrently; the run stops when the root has an outcome, so with `c = IO.never` the statement was false for every Dispatcher (also twin 32), and R32's fact did not show that task 1 was submitted. Fix: with a concurrent submitter the body returns that fiber and the root joins it before the late submissions (`HLam.tailK`, `joinK`; the program of every other input is unchanged, so runs R01-R31 are the same). R32 now shows "accepted, not rejected, never run" (`accepted`: the submission result is in cell 6); twin 32 meets the conclusion on that input. Lesson: a statement of the form "when the root is done, every X happened" needs the root to wait for every actor that does X.

**Review batch 17 (B2, fixed):** with `c = IO.canceled` the submitter cancels itself before it submits; the root joins `Canceled` and ends `Succeeded(())`, so the conclusion "threw or ran" was false for every Dispatcher (confirmed on fixed twin 32 and on `sequential`: task 1 `accepted = false`, `rejected = 0`, `status = 0`). New conclusion: every **accepted** submission ran (`accepted j = true → status j = 2`); `accepted` now also sees `unsafeRunAndForget` (the harness saves `some ()`; runs R10-R14 regenerated; only R10, R12, R13 changed, in cell 6 only, review batch 18). A Dispatcher that rejects everything meets it vacuously; the success companion is `dispAwaitDrains` (variant 1, "submit raises", breaks it: `awaitDrains_v1`). R32 unchanged (accepted, never run); R33 (twin 32) and R34 (witness) now show task 0 accepted and ran, task 1 not accepted. Lesson: in "every X happened" claims, quantify over the X that the program actually did (accepted submissions), not over the X it was asked to do. Smoke after the fix (30 runs, the submitter's prefix `c` random among `IO.pure`, `IO.cede`, `sleep 1`, a raise, `IO.canceled`, `IO.never`): v3.7.1 12/30 violating, twin 32 0/30 (27 done).

**C4 (open item, before any proof):** the impure calls are one atomic step each (`submitIO`, `cancelIO`), and `UnsafeUnbounded.take` throws `FailureSignal` only on an empty list. The real calls have visible intermediate steps (`doneR` read, then the queue offer, `DP:293`, `:331-338`, `:632-637`; the CAS loop of `cancel`, `DP:341-364`; a half-done `put`, `UU:52-86`). Refutations on atomic steps are real schedules, and open statements are not harmed; but before a Dispatcher entry becomes `proven`, split these calls into their visible steps or prove a reduction lemma.

**C1 (done):** one consistent run with the final harness (`-XX:hashCode=2`, `DispatcherShim`, the `pollVal` fix, the final generator): `opcount.py --seeds 91 92 93`, cases 0-40,500 per seed, `--boost tpl_disp=12`, 9 processes: **121,500 cases, 121,500 agree**, 0 unsupported, 0 mismatches. Agreeing cases per op (seed 91 / 92 / 93): `dUse` 103,049 (34,328 / 34,413 / 34,308), `dSubmit` 93,792 (31,205 / 31,257 / 31,330), `dForget` 60,535 (20,177 / 20,151 / 20,207), `dCancel` 52,132 (17,334 / 17,382 / 17,416), `dPoll` 79,625 (26,525 / 26,542 / 26,558). Smoke after the B1 fix (30 runs per row): `noLostSubmission` v3.7.1 15/30 violating, twin 32 0/30; other rows unchanged.

## Results

- **Difftest** (`opcount.py --seeds 91 92 93`, cases 0-38,000 per seed, `--boost tpl_disp=12`, 18 processes): 114,000 cases, 113,995 agree, 0 unsupported. Agreeing cases per op: `dUse` 99,647, `dSubmit` 90,802, `dForget` 58,584, `dCancel` 50,425, `dPoll` 77,057 (each over 3 seeds, about a third per seed). Execution coverage (sample of 885 cases with `dUse`, seed 94): a dispatched effect's marker is in the trace in 153 (17%), a poll of a completed Future in 46; the rest end earlier (the appended scenario follows a random program, which can raise, cancel or end by fuel) or lose the effect (CE-0091).
- **Mismatches (5, none a model bug):** (1) `g91-18199`: harness bug of the Scala side (`pollVal` mapped only `UserError`, while `attempt` maps `TimeoutException` too, `CodeOf`); fixed; the case agrees; the last 6,000 cases ran with the fix. (2) `g91-21111`, `g91-30579`, `g92-10716`, `g93-24799`: **harness limit** — each case has a track V `Supervisor` scenario (≥ 2 `supervise`) and a Dispatcher scenario, so two `Supervisor` maps hold ≥ 2 entries. Scala orders each map by identity hashes, independently; the Lean alternatives apply one permutation (by insertion index) to all maps (`Env.supOrder`), so some order pairs are missing. Shown: the same case gives different Scala schedules alone and inside its batch JVM (`g91-21111`, `g91-30579`; `g91-21111` agrees alone and mismatches in a 12-case batch), and with either scenario removed all 8 reduced cases agree. Fixed in the harness afterwards: `run.sh` and the golden-test JVM use `-XX:hashCode=2` (all identity hashes equal), so Scala iterates every map in insertion order in every batch; this also fixed 11 `CasesSuite` failures of `supervisor.jsonl` that were on `main`, and a self-test prefix violation (raw: identity-hash order). The generator is not capped; it only skips the Dispatcher scenario in cases with `maxSteps ≤ 5` (where it cannot run). With the final harness all 5 former mismatches agree, `g91-21111` gives the same schedule alone and in its batch, the CI-shaped run (`drive.py run --seeds 1 2 3 --n 2000`) has 6,000/6,000 agreeing cases, and a fresh sample (`opcount.py`, seeds 91-93, cases 40,000-41,000, boost 12) 3,000/3,000 (agreeing per op: `dUse` 2,514, `dSubmit` 2,271, `dForget` 1,434, `dCancel` 1,264, `dPoll` 1,958).
- **Kernel:** 34 runs, 88 chunk modules, all built: first chunks 1-2.3 min, 5.2-7.2 GB; later chunks ≤ 2 GB. Axioms of the refutations: `propext`, `Classical.choice`, `Quot.sound`.
- **Smoke** (`lake exe dispsmoke 30`, 30 runs per row, random inputs and schedules, hypotheses evaluated: 0 failures): v3.7.1 has 0 violations of the six open statements; `awaitDrains` 15/30 and `noLostSubmission` 17/30 (the bugs); fixed twins 31 and 32: 0/30. Wrong variants: `runsOnce` v4 2, v12 7; `awaitDrains` v1 26, v3/v9/v11/v13 30, v16 28; `closedRejects` v19 14 (v15 0: its runs block, see R20 for the kernel break); `seqFifo` v18 5; `cancels` v20 18; `noDeadlock` v2 25, v6 9, v10 24, v14 30, v15 15; `cancelStops` v5 15, v7 15.
- No proof of the open statements yet: a proof needs a state invariant over `Step`/`SchedP` (as the other Phase 6/7 open entries).
- **Smoke with repaired draws** (Phase 8 batch 8.4, track S, review batch 23 C3): every input value and the schedule draw of `dispsmoke` read bits 16 and up (`x / 65536`); the seed multiplier is 2654435761. The tool prints a coverage check (the `(par, aw, n)` triples each statement can draw, cases with `k > 1`, concurrent and late submitters, cancels, `unsafeRunAndForget`; `schedCheck`) and exits 3 if a triple is missing or the schedules are weak; it exits 1 if v3.7.1 violates an open statement, a fixed twin violates its statement, or a hypothesis fails. `dispsmoke 1000 13000000 v0`: every triple drawn; 781 preemption patterns, 575 seeds with no preemption, 1188 with two in a row (old: 127, 0 consecutive); 0 violations of the six open statements; `awaitDrains` 415 and `noLostSubmission` 407 (CE-0091, CE-0090); twins 31 and 32: 0. `dispsmoke 100 13000000` (variants): every wrong variant breaks its statement except `closedRejects` v15 (its runs block, as before).
- Lesson: the old draw `x % 2` then `next(x) % 2` gave `aw = !par` in every input, because the LCG parity flips at each step. A linear seed map (`seed * 7919`) also makes bit 16 of the first draw nearly constant over 40 consecutive seeds; the golden-ratio multiplier fixes that.

## See Also

- [Phase 8 search](../methodology/phase8-search.md): track N7 (CE-0147)
- [Supervisor model](supervisor-model.md)
- [Resource use, allocated, both](resource-use-both-model.md)
- [Bug history](bug-history.md)
- [Differential testing](../methodology/differential-testing.md)
- [Kernel evaluation of the model](../lean/kernel-evaluation.md)
- [Agent workflow](../methodology/agent-workflow.md)
- [Phase 7 batch 7.2 gate report](../methodology/phase7-batch2-gate-report.md) (review batch 16: gate FAIL, B1)
