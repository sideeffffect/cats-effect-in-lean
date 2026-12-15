# Review batch 28 (2026-12-15): Phase 8 batch 8.8 gate (tracks N3 and Q3)

Reviewer: independent agent. It did not write the code. It read the diff `9550d58..20f9b8e` (`Registry.lean`, `RegistryHeavy.lean`, `lakefile.lean`, `inventory/inventory.csv`, `bugs/CE-0143.yaml`, `reproducers/CE-0143/Repro.scala`, `spikes/timeout-uncancelable/Probe.scala`), `Props/Phase8/TimeoutUncancelable.lean`, `Proofs/Phase8/TimeoutUncancelable.lean`, `Props/Phase8/DeferredOnce.lean`, `Proofs/Phase8/DeferredOnce.lean` (statement list), `Props/Phase8/GuaranteeBracket.lean`, `Props/Phase8/GuaranteeCaseBracket.lean` (`UserFnOK`), `Proofs/Phase8/GuaranteeBracketWitness.lean` (statement list), `Proofs/Phase8/QueueChild.lean` (diff), `Proofs/Phase8/QueueSegs.lean`, `Model/WellFormed.lean` (clauses, `WellFormed`), `Model/Syntax.lean:340-372` (`IO.deferredGetOf`), `Model/Run.lean:47-63` (`Summary`), `Std/QueueConcurrent.lean:540-556` (`mkAbs`), `Model/Bracket.lean:290-302`, the raw notes of tracks N3 and Q3 and of the batch 8.8 start, the wiki changes, and the Scala source at `v3.7.1` (`~/Projects/cats-effect`, read only, HEAD `eb0cc258` not changed). It did not run a build, Lean, a test, sbt, scala-cli or a smoke tool. Read-only commands only: `git log`/`git diff`/`git grep`/`git merge-base`; `gh run list`/`gh run view` on this repository; `python3 scripts/check_forbidden.py` (exit 0); `python3 scripts/check_wiki.py`.
Reviewed commit: `20f9b8e`. Range: `9550d58..20f9b8e` (track N3 `213ec3e`; track Q3 `4144702`, `10bec2a`, merge `20f9b8e`).
Rubric: `AGENTS.md` sections 5 and 6 (MIRROR, PROPERTY, SETTLED, wrong-function test; when unsure, the answer is no); decisions 27, 53, 58; review batch 27 (conditions C1–C3).
Abbreviations: `IOS` = `core/shared/src/main/scala/cats/effect/IO.scala`, `DS` = `kernel/shared/src/main/scala/cats/effect/kernel/Deferred.scala`, `IOD` = `core/shared/src/main/scala/cats/effect/IODeferred.scala`, `GT` = `kernel/shared/src/main/scala/cats/effect/kernel/GenTemporal.scala`, `Q` = `std/shared/src/main/scala/cats/effect/std/Queue.scala`, `P8` = `CatsEffectInLean/Proofs/Phase8/`.

## Summary

| # | Entry | Status | MIRROR | PROPERTY | SETTLED | Wrong function | Verdict |
|---|---|---|---|---|---|---|---|
| 1 | `core.IO.timeoutTo.uncancelableNoFallback.pos` (restated) | open | yes | **no**: a `timeoutTo` that always throws a *fatal* error meets it (`fatal` summaries are not compared) | open | always error, never run, never return, different value, run twice: fail it (3 kernel, 2 argument); **always fatal: meets it** | **HOLLOW** (C2) |
| 2 | `core.IODeferred.completeOnceWakesAll` (new) | open | yes (citation slip, N2) | yes | open | pass (kernel: lost wake-up, two winners, value without winner) | FAITHFUL (statement) |
| 3 | `core.IO.guarantee.unitBracket` (new) | open | yes | yes (`WellFormed f` is a type invariant) | open | input-level (kernel: release dropped, finalizer never run) | FAITHFUL (statement) |
| 4 | `std.Queue.Concurrent.seqSpec` (note) | open | unchanged | unchanged | open | unchanged | last verdict stands (note accurate; N4) |
| 5 | `std.Queue.Async.seqSpec` (note) | open | unchanged | unchanged | open | unchanged | last verdict stands |
| 6 | `core.IO.timeoutTo.uncancelableNoFallback` (note, citations) | refuted (CE-0143) | yes (N1 of review 27 fixed) | unchanged | unchanged | unchanged | FAITHFUL stands |

"Unchanged": `prop`, `rows`, `status`, `thm` of rows 4–6 did not change (`git diff 9550d58..20f9b8e -- CatsEffectInLean/Registry.lean`: only `note` text).

This batch: 3 rows judged (1 restated, 2 new): 2 FAITHFUL (open), 1 HOLLOW (open). 3 rows with note-only changes keep their last verdict.
Audit (recounted from both registries, `status :=`): 122 entries, 7 proven, 21 refuted, 94 open (`Registry.lean` 108: 2/17/89; `RegistryHeavy.lean` 14: 5/4/5). No new bug record.
Blockers: none. Gate batch 8.8: **PASS on conditions C1, C2, C3** (section 7).

---

## 1. Track N3: `core.IO.timeoutTo.uncancelableNoFallback.pos` (restated, review 27 C2)

### MIRROR

- Same root and mirror as batch 27 (`Timeout.timeoutToIO`, `Model/Timeout.lean`, mirror of `IOS:850-860`; not changed in this range). The comparison program `rootSrc k = IO.ref(0).flatMap(_ => IO.uncancelable(k))` is a new harness closure `HLam.afterSrc` (tag 3); its code is `.uncancelable (.user k)`, the same source term as the left side of the race. `HEnv` fixes it as mirrored (`HLam.call`), user code stays free.
- Citations re-checked at `v3.7.1`: "will always wait … will return the source's outcome" `IOS:833-835`; "If the source in uncancelable" `IOS:840`; Scaladoc range `IOS:828-849`; `GT:86` (`timeoutTo`) and `GT:121` (`timeout`). All correct.
- Answer: **yes**.

### PROPERTY

- Conclusion: token `0` ∧ `SourceOutcome env k o`. `SourceOutcome`: if `isRootResult o.summary` (`done oc` or `blocked`), some run of `rootSrc k` in the same environment has the same `resultKey`. `resultKey` erases only handle names inside a `Succeeded` value (`eraseH`: fiber, `Ref`, `Deferred`, poll and cont ids to `0`; odd closure ids to `1`; even closure ids, numbers, booleans, errors and the outcome shape stay). The source is the same Scaladoc paragraph (`IOS:833-835`), so this is the half that review 27 asked for.
- Wrong-function test, by function (my own check):
  - always error (non-fatal): breaks (`errCall_breaks`, kernel). Sound by reading: `breaksPos_of_run` discharges `HEnv'`, `constProg`, `WellFormed` and `outcomes`; `src7_summary` gives `Succeeded(7)` for every source-alone run (all fuel via `src7_nil`, all pick lists via `src7_pick`, `runs_of_nil_pick`, `outcomes_eq_of_runs`).
  - never run the source (`IO.unit`): breaks (`unitCall_breaks`). Return a different value: same mechanism; `eraseH` keeps plain values, so any wrong non-handle value differs from `7`.
  - never return: breaks (`neverCall_breaks`: `blocked` is a root result; the source alone never blocks on `pure 7`).
  - run the source twice (`src *> src` or `src <* src`): breaks on some input, by argument, no kernel check. User code may see the number of `Ref` cells (`WellFormed` clause 4; a new cell's id is that number; `mirror7_run` shows the `timeoutTo` machinery allocates no `Ref`). Body `IO.ref(0).flatMap(r => if r is cell 1 then IO.pure(7) else IO.never)`: the source alone and the mirror end `Succeeded(7)`; a second copy of the source gets cell 2 and never returns, so the root ends `blocked` (or with the second result); neither is a source-alone summary. Scala analogue: a global counter in `IO.delay`. N3 asks for a kernel form.
  - **always throw a fatal error** (a timeoutTo body thunk that returns `.throw { kind := .fatal }`, `IO.delay(throw new VirtualMachineError …)` in Scala): the run ends with summary `fatal e` (`Model/Run.lean:49`). `isRootResult (.fatal _) = false`, so `SourceOutcome` holds vacuously; the token is never written. The conclusion holds on **every** input. The same holds for a wrong function that ends `uncaught` or `aborted` (`aborted` is model-only, ill-typed, not a Scala behaviour).
- The reason for the exclusion is correct (an escaped fiber of `body` can end the run `fatal` between the source fiber's end and the root's end only with `timeoutTo`: the observation cut). But the exclusion admits a broken function, and no companion rejects it. Precedent (review 19 `std.AtomicCell.implTwin`, review 27 row 2): a wrong function that meets the theorem is acceptable only with a named companion.
- Virtual-time limit: kept in the note and the module doc ("A proof would hold for virtual time only … CE-0143 stays the record for the real runtime"). Good.
- Not compared on purpose: `out`, `refs`, `reports`. A wrong function that duplicates the source's side effects without a change of the root result passes the summary check; the cell-count argument above catches the duplication only through the result. Acceptable for this row because the result is what `IOS:835` promises; recorded as a limit (N3).
- Answer: **no** (one wrong function class still meets it).

### SETTLED

- Open. `pos_satisfiable'` meets all hypotheses and both conjuncts on the witness (body `IO.sleep(5)`, `d = 1`; `posSrc_run` gives the source-alone observation; the `SourceOutcome` witness is `posObs` itself, because the root summary is `done (succeeded unit)` in both runs). Sound by reading. `mirror7_run` shows that the mirror meets the conclusion on the wrong-function input.

### Wrong-function test

- **fail** for "always fatal" (and "always uncaught"); pass for the five classes above.

Verdict entry 1: **HOLLOW** (narrow; statement only, open, no settled claim depends on it). Review 27 C2 is closed in its letter (always error and never run the source are rejected, kernel `errCall_breaks`); the residual hole is the new C2.

### Smoke

Counts copied from the track N3 note, not re-run: `tosmoke` 225,123 runs with `d > 0`, 0 token violations, 0 outcome misses after the escalation step (4 sampling misses before it, each resolved); real library `SmokeOutcome.scala` 1500 runs, 0 misses. The escalation is a legitimate fix of the sampled existential, not a deleted case: the source-alone run was found for each.

## 2. Track N3: `core.IODeferred.completeOnceWakesAll` (D1, open)

### MIRROR

- The `Deferred` operations are the run-loop mirror of `IODeferred` (`RtFn.deferredDefer`, `deferredFlatten`, `deferredComplete`; Phase 2/6, difftest ops `deferredNew`, `deferredGet`, `deferredComplete`). `getK` calls `IO.deferredGetOf i (v.deferred i)` (`Model/Syntax.lean:359`) when the `flatMap` function runs, which is `def get: IO[A] = cell.get()` (`IOD:71`) evaluated at call time: `IO.pure(a)` if completed, else `initial` (`IOD:23-57`). `complete` is `.delay (.rt (.deferredComplete i v))`, `IOD:62-69` (`IO { CAS; callbacks(Right(a)); true/false }`). `IO.deferred` = `IO(new IODeferred)` (`IOS:1824`). The harness (`DLam`, namespace 153) only starts, cancels and joins fibers and emits events; it uses the mirrored `IO.cancelOf` and `IO.joinOf`.
- Citations: `DS:29-48` (class doc) correct; the quoted sentences are at `DS:33-41`, not `:32-40` (N2); `DS:243-254` starts at `trait DeferredSink` (the sentence `:246-249` is correct); `IOD:21-80` correct; `IOS:1824` correct.
- Answer: **yes** (citation slip only).

### PROPERTY

- Source (c): `DS:33-41` and `DS:246-249`: completed exactly once; `complete` on an empty `Deferred` sets the value, notifies all blocked readers, returns true; on a completed one returns false; `get` returns the content. Three claims: root `Succeeded(())` (every non-canceled `get` returns: no lost wake-up), exactly one `Right((v, true))`, every `Left(a)` has a `Right((a, true))`.
- Quantified over every script (any number of getters and completers, any values, any order), any subset of getters canceled after all starts (this reaches the `clear()` finalizer path of a waiting `get`, `IOD:28-37`), every fuel and pick list. Hypothesis `HasCompleter`: without a completer, `get` blocks as documented (`DS:36`), so item 1 would be false for a correct `Deferred`; this is a documented precondition of the claim, not an assumed-away case.
- User code: the `Deferred` API takes values, not functions, so there is no callback to make raise or run twice. The interesting concurrency cases (concurrent completes, get before/after complete, cancel of a waiting get) are all in the schedule space. Completers are never canceled: a canceled completer may not complete, so items 1–2 would not follow from the Scaladoc; leaving it out is correct. Answer: **yes**.

### SETTLED

- Open. `deferredOnce_satisfiable` (script getter, completer 1, canceled getter, completer 2; FIFO, 400 fuel) meets all hypotheses and the claim. Sound by reading the statement list; the kernel `decide` is checked by CI.

### Wrong-function test

- Kernel: `getNever_breaks` (lost wake-up: blocked), `completeTrue_breaks` (two winners), `getZero_breaks` (a value with no winner). By argument: "complete always false" (0 winners, item 2), "complete overwrites the value" (a later `get` returns a loser's value, item 3, values are free). **pass**.

Verdict entry 2: **FAITHFUL** (statement; open). The `AsyncDeferred` twin (`DS:90-190`) has no Lean mirror; the real-library smoke covers it (counts from the track note: 1000 scripts, 0 violations, both implementations).

## 3. Track N3: `core.IO.guarantee.unitBracket` (G1, open)

### MIRROR

- `guaranteeIO` (`Model/Bracket.lean:290`) mirrors `IOS:496-501` (`uncancelable`, `poll(this).onCancel(fin).onError(fin.reportError).flatTap(_ => fin)`); `bracketIO` (`:302`) is `bracketCase(use)((a, _) => release(a))` (`IOS:338-339`) → `IO.bracketFull(_ => this)` (`IOS:370-371`) → `IOS:1826-1830`. The Bracket mirror was reviewed in Phases 6–8 and did not change in this range. Citations `IOS:490` (the equivalence line) and `IOS:476-494` correct.
- Answer: **yes**.

### PROPERTY

- Source (c): `IOS:487-491` "This equivalence always holds: `io.guarantee(f) <-> IO.unit.bracket(_ => io)(_ => f)`". `IOEqv` (`EqvP`) compares result, emitted values, final `Ref` cells and reports, over all schedules with preemption.
- Hypothesis `WellFormed lib [] env (ioOf fs)` (the reviewer flag): this is decision 27, a type invariant: `progOK` says `f` names no forged fiber, poll or cont handle and only library closures that the public API builds; the user-code clauses are the same `∀ id` clauses as in `WellFormed (ioOf s)`. It does not exclude a finalizer that raises, cancels itself, suspends, never returns or emits. With `H0 = []`, `f` holds no handle from an outer scope, the same restriction as for `io` and as in the reviewed twin (`core.IO.guaranteeCase.unitBracketCase`, review 26: FAITHFUL). `io` and `f` still interact through emitted order, reports and the cell counter, which `IOEqv` compares. So it is an allowed hypothesis and does not assume away the interesting case.
- Limit carried over from the twin (review 26 N4): `EqvP` has no outside cancel, so the `onCancel(finalizer)` path is reached only by self-cancel inside `io`. The real-library smoke uses outside cancel (track note). Answer: **yes**.

### SETTLED

- Open. `guaranteeIsUnitBracket_satisfiable`: both exact sets `{Errored(E2), out [3]}`. Sound by reading the statement list.

### Wrong-function test

- `wrongRel_differs` (`rel = _ => IO.unit`) and `wrongGuarantee_differs` (never runs `f`): both give `{Errored(E2), out []}` on one input. Input-level, as for the twin (accepted in review 26 N5). **pass**.

Verdict entry 3: **FAITHFUL** (statement; open).

## 4. Track N3: N1/N2 of review 27 and CE-0143

- All slips of review 27 N1 are fixed in `Props/Phase8/TimeoutUncancelable.lean`, the registry note, `bugs/CE-0143.yaml` (`files`, `promised_by` now `:800-801, :833-834`), `Repro.scala`, `Probe.scala`. `git grep` for `IO.scala:843`, `GenTemporal.scala:85`, `:120`, `:831-832`, `825-849` outside `raw/` and `review/`: no hit. The track N2 raw note keeps the old numbers (raw is immutable; correct).
- N2 of review 27: both query lines are in `duplicates.queries`. Done.
- The reproducer changed only in comments; the track reports `REPRODUCED CE-0143` on v3.7.1 after the change (not re-run by me). The series/3.x result of track N2 still applies (no code change).

## 5. Track Q3: exact blocking states and `QueueSegs`

### Review 27 N6 (closed)

- `offer_full_bounded_blocks` and `take_empty_blocks` now end in exact states `offerBlocked`, `takeBlocked`: every fiber field (object stack, finalizers `blockedFins` = `monitorDeregister`, `contGetFin`, `deferredClear`, queue cleanup under `evalOn 0`; continuation stack; `suspended`) and every changed heap field (`refs` with the new taker/offerer `d = h.deferreds.length`, `conts` with cell `h.conts.length` `waiting` for fiber 1, `handles + 1`, `deferreds` with the callback `(h.handles, h.conts.length)`, `out`). `ready`, `trace`, `broken` are the frame (`{ h with … }`). The old 8-field facts are kept as `*_facts` lemmas, by `rfl` from the exact state. **N6 closed.**

### `QueueSegs` (heavy)

- Free data, checked per theorem: object id `o` with `DecQ`/`DecS` hypotheses (discharged for the real id by `decQ_objId`, `decS_syncObjId`); kind `k`, `cap`, contents `q`, size `n` where the branch allows; resume tag `rt`; callbacks `cbs`; fiber table `fs`; heap `h`/`H` except the stated fields; script tail `ss`/`rest`; join cell index `c`/`ci` and handle `hd` at the root positions; for `cede`, any heap `H` and, after the resume, any heap `H'` and table `fs'`. Statements end in exact states (`chain_eq`, `cases rest <;> rfl`). This matches "over a free frame".
- Fixed parts (correct for the use, but not listed by the track; N4): the child entry shape `childF` (id 1, only `runTerminusK`, no finalizers, empty mask) at every boundary; `refs` is exactly one cell `[stQ q n]` (no other `Ref`, no earlier takers or offerers in the start state of each child segment); `child_end_initial` and `child_end_waiting` take exactly one callback `[(hd + 1, .join j)]`; `child_end_waiting` and `jp*_done` take a fiber table of exactly two entries with the root at index 0 (`[rootWait …, c]`, `[g, c]`); `cellInit`/`cellWait` belong to fiber 0; `dr_loop` needs `n = q.length`; `root_init_*` start from `Sched.init`'s heap `{ refs := [], ready := [] }`. These fit the start-then-join harness and should be stated as such in the `Spec` instance.
- `root_init_boundedConc`, hypothesis `hc : ¬ (Kind.bounded == Kind.bounded && cap == 0) = true`: this is exactly the guard of `QC.call (.mkAbs k cap)` (`Std/QueueConcurrent.lean:547-548`, "`require(capacity > 0)` (`Q:515`)"), which mirrors `require(capacity > 0, …)` in `BoundedQueue` (`Q:515`) for a `Nat` capacity. It selects the non-throwing branch; it is not a property hypothesis. The `cap = 0` path (the `require` throws, the root errors before `start`) is a separate root path that the `Spec` instance must cover or the harness must exclude by its own precondition (N5). `root_init_droppingConc` and `root_init_circular` have no hypothesis: `mkAbs` throws only for `.bounded`; `assertPositive` (`Q:236-240`) is checked before an `IO` exists, a precondition of the factory (`Std/QueueFactory.lean:16-19`). `root_init_unboundedConc` instantiates `hc` with `intMax` (`Q:101-103`). Correct.
- Frame-problem gap: accurate. Both fibers append to `conts` and `handles` (child: blocking `offer`/`take`, `hBlocked` uses `h.conts.length`, `h.handles`; root: `ioCont` at `jp3`, `joinReg` at `jp5`). A preemption between an allocation and the suspend lets the other fiber append, so the child's blocking segments, stated with `h.conts ++ [cell]`, do not match mid-segment states. The root positions `jp1`..`jp8` already take free `c`, `hd`. The plan (free indices, free list suffixes, idle predicate as a conjunction of two views, a robustness lemma per step) addresses it. Two additions for the plan (N5): the shared `ready` list (both fibers enqueue: root start enqueues fiber 1, the child's join callback enqueues fiber 0) and `trace` (the join callback writes `outcomeCb`) also belong to the per-fiber views; and the `deferreds` list is written by the child only, so it can be in the child view.
- Placement: `QueueSegs` has `import Lean`, is in `HeavyProofs` (`lakefile.lean`) and in `heavyModules` (`RegistryHeavy.lean`), both +1; `set_option autoImplicit false`; no `partial`, `sorry`, `native_decide` (`grep`, `check_forbidden.py` exit 0). No module imports `QueueSegs` (`git grep`). `QueueChild` stays heavy. The new N3 proof modules (`DeferredOnce`, `GuaranteeBracketWitness`, `TimeoutUncancelable`) are in the default target and import no heavy module (`TimeoutUncancelable` imports `Proofs.IO.MonadCancelLaws`, already in `CatsEffectInLean.lean:35`, no `import Lean`). Rules met.
- Registry notes of rows 4–5: accurate (segment list, frame blocker, plan, "Open"). Last verdicts stand.

## 6. Review 27 conditions and the process note (state at 2026-12-15 14:28 UTC)

| Run | Workflow | Commit | State |
|---|---|---|---|
| `49542909755` | CI | `a1af71d` | cancelled (superseded) |
| `49544320163` | CI | `9550d58` | cancelled (superseded) |
| `49556345346` | CI | `213ec3e` | queued |
| `49561711175` | CI | `20f9b8e` (contains `a1af71d`) | pending |
| `49538334680` | Paranoid (heavy), sharded | `e8dda5d` (branch `track-k2`) | **failure**: "Heavy proofs audit and shard export": `FAIL: root union differs from HeavyDecls: missing [], extra ['…Props.Phase7.AtomicCell.HS.ofId?.eq_1', '…Std.AtomicCell.AL.ofId?.eq_1']`; kernels skipped; all heavy module jobs success |
| `49555466426` | Paranoid (heavy), sharded | `71bcf4a` (branch `track-k2`) | in progress (heavy module jobs success; export in progress) |

- **C1 (review 27) open**: no CI run on a commit that contains `a1af71d` has finished; the runs on `a1af71d` and `9550d58` were cancelled by later pushes. It is now covered by the new C1 (run `49561711175` on `20f9b8e`).
- **C2 (review 27) closed in its letter**: the statement rejects "always error" and "never run the source" (kernel `errCall_breaks`, `unitCall_breaks`), the smoke and real-library check of the new form were run, and the virtual-time limit is in the note. The residual "always fatal" hole is the new C2.
- **C3 (review 27) open**: no `paranoid.yml` or sharded `paranoid-heavy.yml` run on a commit with `a1af71d`. The K2 run on `e8dda5d` failed in its own coverage check (an exact union check found two extra `eq_1` declarations): a tool or scope defect of the new workflow, not a kernel rejection; no kernel ran. The check did its job (it refused a mismatched union). Replaced by the new C3.
- **Process note** (orchestrator): `20f9b8e` was pushed before `difftest/py/selftest.py` and `scripts/check_heavy_module.sh … QueueChild` had passed (the self-test failed its `dt < 60` check at 71.8 s under load). Both passed afterwards on the same commit (self-test 44.6 s; heavy module check: 112 constants, 0 forbidden axioms, 0 unsafe/partial, sandbox replay OK; copied from the orchestrator's report, not re-run). Judgment: a deviation from `AGENTS.md` "Run what CI runs … Do not push if one fails" (the checks had not finished, and one had failed). No code changed after the checks, the `60 s` limit was not touched, and both checks now pass on the pushed tree, so nothing else is needed for this commit beyond C1 (the CI run on `20f9b8e` is the independent confirmation). For later pushes: wait for all local CI-equivalent checks; if a timing check fails under load, rerun it when the load is lower before the push; never raise the limit (N6).

## 7. Gate judgment

**Batch 8.8: PASS on conditions C1, C2, C3.** No blocker. Track N3 closed review 27 C2 in its letter and fixed N1/N2; the restated `.pos` row still admits one wrong function (always fatal), so it is HOLLOW until C2; it is open, so no settled claim depends on it. D1 and G1 are faithful statements of promised behaviour with kernel wrong-function checks and satisfiability witnesses. Track Q3 closed review 27 N6 with exact end states, added the missing segments over free data with correct placement, and stated the frame-problem blocker and plan accurately. No row changed status.

## Blockers

None.

## Conditions

- **C1** (batch 8.8 gate; replaces review 27 C1): CI green on `20f9b8e` (run `49561711175`) or on a later docs-only commit that contains it: "Lean build and proof checks" (default target with the restated `TimeoutUncancelable`, `DeferredOnce`, `GuaranteeBracketWitness`), the "Heavy module" jobs that build `QueueChild` and `QueueSegs`, and "Heavy proofs audit". If a job fails for memory or time, report it with the log line; do not change a gate.
- **C2** (row `core.IO.timeoutTo.uncancelableNoFallback.pos`; before any proof attempt): make the statement reject a `timeoutTo` that always throws a fatal error (and one that ends `uncaught`). Options: (a) compare `fatal`/`uncaught` summaries too, against a source-alone program whose observation cut lets escaped fibers run to the same point; or (b) register a companion for ordinary inputs, for example "if no user call throws a fatal error, the run does not end `fatal` or `uncaught`", and name it in the note. Add a kernel `fatalCall_breaks` (all hypotheses hold with the wrong closure semantics). Until then the row counts as HOLLOW.
- **C3** (replaces review 27 C3): one `paranoid.yml` run and one sharded `paranoid-heavy.yml` run (after the review of the track K2 workflow) on a commit that contains `20f9b8e`; record each kernel's result in `raw/`. A kernel that rejects a constant is a blocker. A coverage-check failure (as on `e8dda5d`) or a timeout: record it with the log line; fix the tool, not the check.

## Notes

- N1 (low): C2's option (a) must keep the observation-cut argument of the module doc correct; option (b) is simpler. Either way, keep `SourceOutcome` for `done`/`blocked` as it is.
- N2 (low): `Props/Phase8/DeferredOnce.lean` and the D1 registry note cite the class-doc sentences as `Deferred.scala:32-40`; they are at `:33-41`. The `DeferredSink#complete` range `:243-254` starts at the trait line; `:245-254` is the method with its doc.
- N3 (low): add a kernel `twiceCall_breaks` (body that branches on its new `Ref` cell id, as in section 1) so that "run the source twice" has a kernel form like the other wrong functions. State in the note that `out`, `refs` and `reports` are not compared, so duplicated side effects that keep the result are not caught by this row.
- N4 (low): list the fixed parts of the `QueueSegs` and `QueueChild` segments (section 5) in `wiki/methodology/phase8-proofs.md` and in the next track's plan, so that the `Spec` instance does not read "free frame" as "any state".
- N5 (medium for the queue rows): the frame-problem plan should also put `ready` and `trace` in the per-fiber views (both fibers write them) and cover the `boundedConc 0` root path (the `require` of `Q:515` throws before `start`) or exclude it by a stated harness precondition.
- N6 (process): push only after all local CI-equivalent checks have passed on the pushed tree; record a load-related timing failure and its rerun in the batch note.
- N7: confidence 0.85. Facts come from reading code, diffs and `gh` output, not from a build. CI on `20f9b8e` was pending. Smoke counts, the reproducer output, the self-test time and the heavy-module check figures are copied from the track notes and the orchestrator, not verified.

## Metrics

- This batch: 3 rows judged: 2 FAITHFUL (open: `core.IODeferred.completeOnceWakesAll`, `core.IO.guarantee.unitBracket`), 1 HOLLOW (open: `core.IO.timeoutTo.uncancelableNoFallback.pos`, restated). 3 rows with note-only changes keep their last verdict.
- Phase 8 (reviews 21–28): 29 distinct rows judged: 28 FAITHFUL (4 proven, 9 refuted, 15 open), 1 HOLLOW (open; the same `.pos` row, now with a narrower hole).
- Registry (all phases): 122 entries; 7 proven, 21 refuted, 94 open (recounted).
- Bug records: none new (CE-0144..CE-0159 unused).
- Difftest: no new difftest run. Smoke (from the track notes): `tosmoke` 300,000 runs (2 seeds), `SmokeOutcome.scala` 1500 runs; `dsmoke` 80,000 draws, real-library D1 1000 scripts × 2 implementations × 2 runtimes; `twinsmoke` 300 G1 samples, real-library G1 300 programs.
