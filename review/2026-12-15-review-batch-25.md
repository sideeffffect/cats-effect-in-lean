# Review batch 25 (2026-12-15): Phase 8 batch 8.5 gate (tracks K and P4) and Phase 8 gate

Reviewer: independent agent. It did not write the code. It read `lakefile.lean`, `.github/workflows/{ci,paranoid,paranoid-heavy}.yml`, `scripts/heavy_closure.py`, `scripts/check_heavy_proofs.sh` (header), `CatsEffectInLean/RegistryHeavy.lean` (`heavyModules`, the two moved entries), the diff `2c07df1..79177cd` (`Registry.lean`, `RegistryHeavy.lean`, `SymRun.lean`, `SyncHandoffTactic.lean`, `FuelFix.lean`, `Std/Supervisor.lean`, `Proofs/Phase7/SupervisorWitness.lean`), all of `Proofs/Phase8/MultiFiber.lean` up to the toolkit and the `sfSpec` part, `Model/Sched.lean:168-205`, `Model/SchedP.lean:70-80`, `Model/Step.lean:905-920, 1236-1248`, the raw notes of tracks K and P4, the wiki, and the Scala source at `v3.7.1` (`~/Projects/cats-effect`, read only, HEAD `eb0cc258` not changed). It did not run a build, Lean, a test, sbt, scala-cli or a smoke tool. It ran only read-only commands: `gh run list`/`gh run view` on this repository; `gh search issues` on `typelevel/cats-effect` (duplicate search); `git log`/`git diff`/`git grep`/`git merge-base`; `scripts/heavy_closure.py --from-lakefile` (reads source headers only); a `python3` walk of the `import` lines of the default target; `python3 scripts/check_wiki.py`; `python3 scripts/check_forbidden.py`.
Reviewed commit: `79177cd` (`origin/main`). Range: `2c07df1..79177cd` (track K `cb47ab8`, `14d6262`, `8e5ffce`; track P4 `7ec33e8`, `5185b54`, `2132fc4`; merge `79177cd`).
Rubric: `AGENTS.md` sections 5 and 6 (MIRROR, PROPERTY, SETTLED, wrong-function test; when unsure, the answer is no); decisions 55, 57, 69, 80, 81; review batch 24 (conditions C1, C4; notes N2, N3).
Abbreviations: `SV` = `std/shared/src/main/scala/cats/effect/std/Supervisor.scala`, `QS` = `std/shared/src/main/scala/cats/effect/std/Queue.scala`, `P8` = `CatsEffectInLean/Proofs/Phase8/`, `MF` = `P8/MultiFiber.lean`.

## Summary

| # | Entry | Status | MIRROR | PROPERTY | SETTLED | Wrong function | Verdict |
|---|---|---|---|---|---|---|---|
| 1 | `std.Mutex.lock.seqSpec` (moved to `RegistryHeavy`) | proven (heavy now) | unchanged | unchanged | yes (same `thm`; CI on `79177cd` pending, C1) | unchanged (review 23) | FAITHFUL (last verdict stands) |
| 2 | `std.Queue.Synchronous.tryHandoff` (moved to `RegistryHeavy`) | proven (heavy now) | unchanged | unchanged | yes (same `thm`; CI pending, C1) | unchanged (review 22) | FAITHFUL (last verdict stands; one scenario) |
| 3 | `std.Supervisor.closedNoRun` (note; new variant 13) | open | yes (variant 13 is a wrong function, v0 path unchanged) | unchanged | open | **part 1 now by kernel** (`closedNoRun_v13`); part 2 `closedNoRun_v9` | FAITHFUL (statement) |
| 4 | `std.Queue.twinSeq` (note rewritten, review 24 N3) | open | unchanged | unchanged, but probably false in the model for the unbounded pair (N2) | open | unchanged | FAITHFUL (statement) |
| 5 | `std.Queue.Concurrent.seqSpec`, `std.Queue.Async.seqSpec`, `std.Dequeue.seqSpec`, `std.PQueue.seqSpec` | open (note) | unchanged | unchanged | open | unchanged | last verdict stands |

"Unchanged": the `prop`, `rows` and `status` of rows 1, 2, 4, 5 did not change (`git diff 2c07df1..79177cd` of both registries: rows 1–2 moved verbatim, plus one sentence in `note`, `thm` became a plain name as for every heavy entry; rows 3–5: `note` only).

This batch: 4 named rows judged (rows 1–4), 4 FAITHFUL (2 proven, 2 open). 4 rows with note-only changes keep their last verdict. No row is HOLLOW.
Audit (recounted from both registries, `status :=`): 116 entries, 7 proven, 19 refuted, 90 open (`Registry.lean` 102: 2/15/85; `RegistryHeavy.lean` 14: 5/4/5). It agrees with the orchestrator.
Review 24: N2 closed (kernel row, CI pending). N3 closed (registry note corrected). C1 closed (run `49443065732` success, section 6). C4 (b) closed; (a), (c), (d) open (pending).
New findings: `MultiFiber.Spec` cannot serve a program with timers (N1). `twinSeq` is probably false in the model for the unbounded pair; it is a real code-level twin difference that also contradicts a Scaladoc sentence (N2, candidate note). No new bug record.
Blockers: none. Gate batch 8.5: **PASS on condition C1**. Phase 8 gate: **PASS on conditions C1, C2, C3** (section 7).

---

## 1. Track K: the paranoid export fix (review 24 C4 (c))

### (a) Is this a weakening of a CI gate?

No. Evidence:

1. **No gate file changed.** `git diff 2c07df1..79177cd --stat -- .github scripts tools` is empty. `paranoid.yml`, `paranoid-heavy.yml`, `ci.yml`, `check_heavy_module.sh`, `check_heavy_proofs.sh`, `heavy_closure.py`, `check_export_scope.py`, `run_kernel.sh`, `check_forbidden.py`, `tools/ModuleAxioms.lean` and the axiom allowlist are the same as at `2c07df1`. The only build change is `lakefile.lean`: three new roots of `lean_lib HeavyProofs` (`MutexSeqSpec`, `SyncHandoff`, `MultiFiber`).
2. **Every project constant still meets all six kernels.** The default target is checked by `paranoid.yml` (`lake check --paranoid`, six kernels). `heavy_closure.py --from-lakefile` lists the 14 track K modules and `MultiFiber` as heavy (`FuelFix`, `SymRun`, `SingleFiberDefs`, `SingleFiber`, `SeqEnv`, `ACEnv`, `SymRunAC`, `ACSeqDefs`, `ACSeqStep`, `MutexSeqSpec`, `SyncHandoffTactic`, `SyncHandoffA`, `SyncHandoffB`, `SyncHandoff`, `MultiFiber`). `paranoid-heavy.yml` exports every constant of every heavy-closure module as an export root (`tools/HeavyDecls.lean`, `check_export_scope.py`) and runs all six kernels on it (matrix `default, lean-paranoid, lean4lean, nanoda, con-leche, con-ron`). So a module that left the default target entered the heavy export; none is in neither. The heavy check is weekly, as for every heavy module since decision 55.
3. **The heavy CI jobs also check the moved modules.** `ci.yml` builds every non-root heavy module in a sandbox (`heavy-module`, matrix from `heavy_closure.py`), and `heavy-audit` runs `audit_heavy` over both registries with the axiom allowlist. `RegistryHeavy.heavyModules` equals the lakefile roots (`heavy_closure.py` fails otherwise; I read both lists: 43 roots each, the last three are the new ones).
4. **No `partial` escape.** The rule "a heavy module has no `partial` or `unsafe` constant" is old (`tools/ModuleAxioms.lean`, unchanged). The 14 rewrites make the tactics meet it. They do not relax it.
5. **Track K flag 3: the Lean library was also absent at the last green run.** `git grep "^import Lean" 968c2c2 -- CatsEffectInLean` is empty: no module imported `Lean` at `968c2c2`. At `79177cd` only `SymRun.lean` and `SyncHandoffTactic.lean` import `Lean`, and my walk of the `import` lines from `CatsEffectInLean` (112 modules) finds no `Lean`/`Lean.*` import in the default closure. The lean4lean counts agree: 75,134 declarations at `968c2c2` (run `47833636291`), 78,791 after the fix (local), 185,672 with the Lean library. So the default export after the fix has the same scope as at the last green run, plus the project's new constants. Nothing that the six kernels used to check was removed from their input.

Answer (a): **not a weakening.** The fix moves modules from one six-kernel check to the other six-kernel check; no kernel, constant, module, check or allowlist was removed (review 24 C4 (c) requirements met by reading). The heavy export does contain the part of the Lean library that the tactic constants use (their dependency closure). Track K measured that export locally (85 MB, 16,743 declarations, all six kernels accept, nanoda 0.5 GB). CI must confirm it (C3).

### (b) Do the moved proofs still build, and are they listed and audited?

- `std.Mutex.lock.seqSpec` and `std.Queue.Synchronous.tryHandoff` left `Registry.lean` and are in `registryHeavy` with the same `id`, `rows`, `prop`, `status := .proven`, and `thm` = `CatsEffectInLean.Proofs.Phase8.MutexSeq.mutexSeqSpec_proven` / `…SyncHandoff.syncHandoff_proven` (same theorems). `thm` is now a plain name (single backtick), as for the other heavy entries; `audit_heavy` resolves it in the sandbox and checks that its type is the `prop` and its axioms.
- `Registry.lean` no longer imports `SyncHandoff`, `MutexSeqSpec`, `ACSeqStep`. `ACSeqStep` is now in the heavy closure (it imports `SingleFiber`), and `ACSeqSpec` (heavy root) still imports it. The AtomicCell chain (`ACEnv`, `SymRunAC`, `ACSeqDefs`, `ACSeqStep`, `ACSeqK0`, `ACSeqK1`, `ACSeqSpec`) is heavy now in full; `acSeqSpec_proven` was already in `RegistryHeavy`.
- The proof modules `SyncHandoffA/B`, `MutexSeqSpec`, `SemSeqSpec`, `ACSeqK*` did not change in this range. Only the tactics changed. So the theorems are the same text; the kernel checks them again on the rebuilt tactic output.
- CI evidence: none yet for the new layout. Run `49453185642` on `8e5ffce` was cancelled; run `49454750378` on `79177cd` is pending. Track K reports a local `check_heavy_module.sh` on the 14 modules (OK, 1,248 constants) and on `SemSeqSpec`, `ACSeqK0`, `ACSeqK1`, `ACSeqSpec` (OK, 54 min). I did not verify these. C1.

### (c) Do the FuelFix rewrites keep the tactics sound?

- Yes, by construction. `step_norm`, `sym_run` and `sym_run_ac` are `MetaM`/`TacticM` code. They build proof terms; the kernel checks each theorem that uses them. A wrong tactic makes a proof fail, it cannot make a false theorem. No rewrite adds a declaration by `addDecl`, an axiom, `ofReduceBool` or `native_decide` (I grepped the diff). `check_forbidden.py` exit 0.
- `fuelFix fuel out F := Nat.rec out (fun _ ih => F ih) fuel` (`P8/FuelFix.lean`) is total; `out` throws an error, so fuel exhaustion fails the tactic. Depth bounds (10,000 for `symNorm` and `step_norm`, 64 for `unblock`, 40 for `explain`) are larger than or equal to the old depth checks, so a proof that worked before cannot fail for depth.
- `Chain` became `noncomputable` (a `Prop`-valued definition; no logical change).
- Loops in `unfoldToId` and `natNorm'.lit?` use `for`/`while` from core; the `partial` constants of core are not constants of the module, so the module check is not bypassed. The check is the unchanged tool.

Answer (c): **sound.** Build-time cost and completeness can change (a tactic can now fail where it worked), but CI shows that (C1).

## 2. Track P4: `std.Supervisor.closedNoRun`, variant 13 (review 24 N2)

### MIRROR

- `Std/Supervisor.lean`, arm `kTok`, `sp.rs = .none`: `if sp.v == 13 then .flatMap (.start (ioOf src)) (SLam.monNone c.toVal).fn else <old code>`. The `else` branch is the v3.7.1 mirror, unchanged (`D.ofVal? fa` → `start (dIO dfa)`, where `fa` is the gated `insertResult.get.ifM(fa, …)` of `SV:304-311`). Variant 13 starts the raw user source `src`: the gate is missing, the rest (`monNone` = `start(fib.join.guarantee(fin))`, `SV:290-292`; `add`, `insertResult.complete`, the `done` re-check and the raise `SV:313-323`) is the same. This is exactly the wrong function that review 24 N2 asked for. The variant list in the module doc names it as "not Cats Effect code". The `Some(restart)` branch is not changed (`checkRestart = None` only, flagged by the owner). One wrong function is enough for the test; the statement quantifies over both values of the restart flag, so the `None` case must hold.

### Wrong-function test (part 1, now by kernel)

- `closedNoRun_v13 : ¬ supClosedNoRunV 13` (`Proofs/Phase7/SupervisorWitness.lean`): `rejectedC (runK … 800 csV13 13) 0 = 1` and `runsC … 0 = 1` by `decide +kernel`; part 1 of the hypothesis gives `runsC … 0 = 0`; `omega`. Schedule `csV13 = replicate 37 (.pick 0) ++ [.preempt, .pick 1]`: FIFO up to the `start` of the late child, then a preemption of the root and a pick of the child. This is the schedule that review 24 described ("runs the new fiber before the raise").
- `closedNoRun_v13_sched_v0`: the same schedule on v0 gives `rejectedC 0 = 1`, `runsC 0 = 0`. So the variant breaks part 1, not the schedule. Good control.
- CI: `SupervisorWitness` is a heavy root; the `79177cd` run is pending (C1). The registry note and `supervisor-model.md` give the facts correctly.

Verdict entry 3: **FAITHFUL** (statement, open). **Review 24 N2 closed** when C1 passes.

## 3. Track P4: `MultiFiber.outcomes_of_spec`

No registry row uses it yet. I judged it as infrastructure, because the queue-family notes now rely on it.

### Statement

- `outcomes_of_spec (S : Spec cfg mm env Q io) : ∀ o, outcomesP cfg mm env io o → Q o` and `halts_of_spec` (every halt of `runSchedStateP … fuel cs (Sched.init mm io)`). Quantifiers: every `M`, `cfg`, `mm`, `env`, `Q`, `io`, every `fuel`, every `PChoice` list (inside `outcomesP`). No hypothesis about the number of fibers. The claim "any number of fibers, all fuel, all PChoice lists" is correct.
- Proof (read): `Inv` over scheduler states (`run`, `idle`, `halted`); `inv_tick` does a case split on `s.cur` and the choice; `preempt` at `EndFiber` is a no-op (`Sched.preemptRun`); `pick n` in the idle case mirrors `Sched.tick`: root outcome → `done`; ready empty → `blocked`; else index `n % length` → `resume` with `eraseIdx`. `inv_runP` by recursion on fuel; `obs_of_inv`. The case split follows `Model/Sched.lean:170-205` and `Model/SchedP.lean:76-78`. Sound by reading; the kernel checks it (CI pending, C1). Axioms reported: `propext`, `Quot.sound`.

### Hidden restrictions (applicability, not soundness)

The obligations restrict which programs can get a `Spec`. They do not weaken the conclusion. I found these:

1. **No timers (N1).** `blocked` demands `h.timers = []` in every good world with no root outcome and an empty ready list. `Sched.tick` advances time there when timers exist (`Model/Sched.lean:200-201`), so a program that ever waits only on a timer (`IO.sleep`, timeouts) has no `Spec`. `resume` also demands that every ready task is a `.fiber` task; `Sched.advance` adds `.timer` tasks. The raw note says the timer obligation is "needed only at the blocked halt", which is true for the proof but hides this limit. The queue-family harnesses use no `sleep` (`grep -c sleep` in `Props/Phase7/Queue.lean` and `Dequeue.lean`: 0), so the planned use is not affected. I corrected `phase8-proofs.md`.
2. `step` must never give `fatal`, `uncaught` or `aborted`, and `heap.broken = none`. A program that can reach such a halt has no `Spec`. Correct for the planned use.
3. `pendingCancel = false` in every running state. `pendingCancel` is set only by an external cancel (`Model/Step.lean:1236-1246`), and `tickP` never issues one (`PChoice` = `preempt | pick`). No restriction in practice.

### Non-vacuity

- `sfSpec` builds a `Spec` from the hypotheses of `SingleFiber.outcomes_of_good`; `outcomes_of_good_via_spec` re-proves the single-fiber lemma from `outcomes_of_spec`. So the obligations are satisfiable, and every proven single-fiber row also follows from the new lemma. A two-fiber instance does not exist yet, so the multi-fiber part is checked only by the proof, not by an instance. The owner says this (estimate: more than one batch).
- Answer: **the statement is general and correct as claimed**, with the applicability limits above (N1).

## 4. Track P4: `std.Queue.twinSeq` note (review 24 N3) and the unbounded pair

### Note

The new note states the N3 point correctly (`SameResults` is ∀/∃ over `outcomesP`; each side needs a halting run per script), adds two correct gaps (`events o.out` vs `o.out`; different rules for the unbounded pair), and points to `MultiFiber` and the missing start-then-join `Spec` instance. **N3 closed.**

### Flag: the unbounded pair

- Scala at v3.7.1: `unboundedForConcurrent = boundedForConcurrent(Int.MaxValue)` (`QS:101-103`); `unboundedForAsync = new UnboundedAsyncQueue()` (`QS:105-106`). The public `unbounded` picks the Async one for every `Async[F]` and the Concurrent one otherwise (`QS:160-167`). Its Scaladoc says: "[[Queue#offer]] never blocks semantically, as there is always spare capacity in the queue" (`QS:151-153`). So the difference is real in the library code, not a model artifact: with a non-`Async` `GenConcurrent[F]`, the `(2^31 - 1) + 1`-th `offer` without a `take` blocks; with `Async` it does not. The model has the same difference (`ruleOf .unboundedConc = .block intMax`).
- Consequence for the row: `twinSeq` quantifies over all scripts, so for the unbounded pair it is **probably false in the model** (a script of `intMax + 1` offers and a final probe). A refutation needs the progress lemma (one halting run per side). This does not make the row HOLLOW: the statement is the documented twin claim (source (a)) and the Scaladoc sentence (source (c)).
- Is it a bug candidate? Yes, as a **candidate note**, low priority: it is a code-vs-doc disagreement and a twin disagreement, reachable through the public API (`Queue.unbounded` for a non-`Async` `GenConcurrent`, for example `PureConc` or a user instance). `likelihood`: very low (needs 2^31 queued elements, about 2^31 × 16–32 B ≈ 32–64 GB of heap). `maybe_intended`: high (`Int.MaxValue` used as "practically unbounded"). A bug record needs a reproducer that prints `REPRODUCED` on v3.7.1. That may be possible on a large-heap JVM with a non-`Async` `Concurrent` instance, but it is a heavy process; I did not try it. Duplicate search (read-only, `typelevel/cats-effect` issues): "unbounded queue Int.MaxValue" (0 results), "unboundedForConcurrent" (1: #3998, unrelated), "unbounded queue Concurrent blocks" (0).
- `AGENTS.md` rule: if only an exotic input refutes a property, also state and settle it for ordinary inputs. So the honest settlement is: refute `twinSeq` for the unbounded pair (needs the progress lemma and a decision about the reproducer), and register a `twinSeq` variant for scripts with fewer than `intMax` offers. Do not weaken the existing row (N2).

Verdict entry 4: **FAITHFUL** (statement, open; probably false in the model, see N2).

## 5. Wiki text corrected by me

- `phase8-proofs.md`, track P4: `blocked` and `resume` exclude programs with timers (N1).
- `phase8-proofs.md`, Limits: the unbounded-pair difference is in the Scala code and contradicts `QS:151-153`; candidate note, not a bug record; ordinary-input variant needed (N2).
- `agent-workflow.md`: review log line for batch 25.

## 6. Phase 8 gate: review 24 C1 and C4 (state at 2026-12-15 03:29 UTC)

| Run | Workflow | Commit | State |
|---|---|---|---|
| `49443065732` | CI | `6ec2b33` | in progress: "Lean build and proof checks" success, every heavy module (with `SupervisorWitness`, `ACSeqK0`, `ACSeqK1`) success, twin jobs and `twin-checks` success; "Heavy proofs audit" in progress |
| `49445245028` | CI | `2c07df1` | cancelled |
| `49453185642` | CI | `8e5ffce` | cancelled |
| `49454750378` | CI | `79177cd` | pending |
| `49405971454` | Paranoid (heavy, dispatch) | `55fc368` | export success (2:46 h); kernel default success (2:12 h); nanoda success (50 min); lean-paranoid, lean4lean, con-ron, con-leche in progress (job limit 350 min, from 00:58) |
| `49453184339` | Paranoid (default, dispatch) | `8e5ffce` | "Independent kernels" in progress (started 03:13) |
| `49453187738` | Paranoid (heavy, dispatch) | `8e5ffce` | "Heavy proofs export" in progress |

- Update before commit (gh run view): run `49443065732` on `6ec2b33` completed **success** (heavy audit included). So **review 24 C1 is closed**. `49454750378` on `79177cd` was queued; the paranoid runs were still in progress.
- Review 24 C1 (state at 03:29): pending. A green CI on `79177cd` also closes it (it contains `6ec2b33` and builds every module of `6ec2b33`; the moved ones as heavy modules).
- Review 24 C4 (a): pending (4 of 6 kernels). (b): closed (`raw/project-decisions/2026-12-15-paranoid-default-failures.md`: both failures, the local nanoda result 27.4 GB, exit 143, command `lake check --paranoid`; track K note: measurements). (c): pending (`49453184339`; `8e5ffce` contains `6ec2b33` and the fix; I confirmed with `git merge-base`). (d): pending (`49453187738` on `8e5ffce`).
- `8e5ffce` does not contain track P4 (`7ec33e8`, `5185b54`, `2132fc4` are not ancestors). So the heavy run on `8e5ffce` does not check `MultiFiber` or `closedNoRun_v13`. The next weekly `paranoid-heavy.yml` (Sunday 2026-12-20 03:41 UTC) on `79177cd` or later is enough for that (C3).

## 7. Metrics

- This batch: 4 named rows judged: 4 FAITHFUL (2 proven: `Mutex.lock.seqSpec`, `tryHandoff`; 2 open: `closedNoRun`, `twinSeq`). 4 rows with note-only changes keep their last verdict.
- Phase 8 (reviews 21–25): 23 distinct rows judged, 23 FAITHFUL (4 proven, 7 refuted, 12 open), 0 HOLLOW (no new distinct row in this batch).
- Registry (all phases): 116 entries; 7 proven, 19 refuted, 90 open (recounted). No new bug record (CE-0142..CE-0159 unused).
- Difftest: no new difftest run in this range.

## 8. Gate judgment

**Batch 8.5: PASS on condition C1.** No blocker. Track K is not a gate weakening: no gate file changed; every moved module is in the heavy closure, which gets the sandboxed build, `audit_heavy`, the axiom audit and all six kernels; the default export after the fix has the scope of the last green run. The FuelFix rewrites are sound because the kernel checks every term. Track P4 closes review 24 N2 (kernel row for part 1) and N3. `MultiFiber.outcomes_of_spec` is general and correct; its obligations exclude timer programs (N1).

**Phase 8 gate: PASS on conditions C1, C2, C3.** The orchestrator confirms them; no new review is needed for that. A kernel that rejects a constant is a blocker and needs a review. Phase 9 needs a separate user decision (`AGENTS.md`).

## Blockers

None.

## Conditions

- **C1** (batch 8.5 gate and Phase 8 gate; replaces review 24 C1): CI green on `79177cd` (run `49454750378`) or on a later docs-only commit that contains it. It must include "Lean build and proof checks" (default target without the moved modules), "Heavy module" jobs for the 15 new heavy-closure modules (`FuelFix` … `MultiFiber`, section 1) and `SupervisorWitness` (`closedNoRun_v13`, `closedNoRun_v13_sched_v0`), `ACSeqK0`, `ACSeqK1`, `SemSeqSpec`, and "Heavy proofs audit" (with the two moved entries). A green `49443065732` on `6ec2b33` alone closes review 24 C1 but not this C1. If a job fails for memory or time, report it; do not change a gate.
- **C2** (Phase 8 gate; review 24 C4 (a), (c), (d), unchanged): (a) run `49405971454` completes; record each kernel's result in `raw/`. (c) `paranoid.yml` run `49453184339` (or a later one on a commit that contains `8e5ffce`) succeeds. (d) `paranoid-heavy.yml` run `49453187738` completes; record each kernel's result. A kernel that rejects a constant is a blocker. A timeout or resource failure: record it with the job log line, and do not change a gate; if a fix needs a user-only change, write it to `QUESTIONS.md` and keep C2 open.
- **C3** (Phase 8 gate): one `paranoid-heavy.yml` run on a commit that contains `79177cd` (the weekly run of 2026-12-20 is enough), so that `MultiFiber` and the variant 13 theorems meet all six kernels; record it as in C2.

## Notes

- N1 (low): `MultiFiber.Spec.blocked` demands `timers = []` and `Spec.resume` demands fiber tasks only, so no program with a pending timer in an idle world (for example `IO.sleep`) has a `Spec`. State this in the `MF` module doc. If a later harness uses timers, add an `advance` obligation.
- N2 (medium for the row, low as a library bug): `std.Queue.twinSeq` is probably false in the model for `(unboundedForConcurrent, unbounded)` at `intMax + 1` offers, and the Scala code has the same difference (`QS:101-106`), contrary to `QS:151-153`. Record a candidate note (`likelihood` very low, `maybe_intended` high; duplicate queries in section 4). When the progress lemma exists, refute the row for the unbounded pair and register a variant for scripts with fewer than `intMax` offers. A reproducer needs about 2^31 elements on a non-`Async` `Concurrent` instance; decide whether that is feasible before a bug record.
- N3 (low, from review 24 N1): still no corollary "every script has an observation". It is now also the blocker of N2.
- N4 (low, from review 24 N4, N5, N7, N8): unchanged.
- N5 (low): variant 13 only covers `checkRestart = None`. Enough for the wrong-function test; a restart-branch variant would also cover `SV:187-221`.
- N6: confidence 0.85. Gate facts come from reading the workflows, the lakefile, the closure script and `git`, not from a build. CI on `79177cd` was pending. Track K memory figures and local kernel runs are copied from its note, not verified.
