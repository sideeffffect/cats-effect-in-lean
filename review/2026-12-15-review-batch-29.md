# Review batch 29 (2026-12-15): Phase 8 batch 8.9 gate (tracks N4 and Q4)

Reviewer: independent agent. It did not write the code. It read the diff `9e3c034..8cebcfa` (`Registry.lean`, `RegistryHeavy.lean`, `lakefile.lean`, `CatsEffectInLean.lean`, `inventory/inventory.csv`, `bugs/CE-0144.yaml`, `reproducers/CE-0144/Repro.scala`, the difftest changes in `difftest/` and `tools/Difftest/`), `Model/IOLocal.lean`, `Props/Phase8/IOLocalThrow.lean`, `Proofs/Phase8/IOLocalThrow.lean`, `Props/Phase8/TimeoutUncancelable.lean`, `Proofs/Phase8/TimeoutUncancelable.lean` (diff and `HEnv'`, `BreaksFatal`), `Props/Phase8/DeferredOnce.lean` (diff), `Model/Step.lean:1100-1110` (`.local`), `Proofs/Phase8/FamChain.lean`, `Proofs/Phase8/QueueFam.lean`, `Proofs/Phase8/FamSymRun.lean` (statement list, `proveRflF`), `Props/Phase7/Queue.lean:415-425` (`ConcKeep`, `ConcAny`), the raw notes of tracks N4 and Q4, the wiki changes, and the Scala source at `v3.7.1` (`~/Projects/cats-effect`, read only, HEAD `eb0cc258` not changed). It did not run a build, Lean, a test, sbt, scala-cli or a smoke tool. Read-only commands only: `git log`/`git diff`/`git grep`/`git merge-base`; `gh run list`/`gh run view` on this repository; `gh search issues` on `typelevel/cats-effect` (read only); `python3 scripts/check_forbidden.py` (exit 0); `python3 scripts/heavy_closure.py --matrix` (prints the CI matrix, no build).
Reviewed commit: `8cebcfa`. Range: `9e3c034..8cebcfa` (track N4 `9aa266f`, `436ce26`; track Q4 `db162f5`, `fe46042`, `bb12580`, `c10be6e`; merge `8cebcfa`).
Rubric: `AGENTS.md` sections 5 and 6 (MIRROR, PROPERTY, SETTLED, wrong-function test; when unsure, the answer is no); decisions 27, 53, 58; review batch 28 (conditions C1–C3, notes N1–N7).
Abbreviations: `IOS` = `core/shared/src/main/scala/cats/effect/IO.scala`, `IL` = `core/shared/src/main/scala/cats/effect/IOLocal.scala`, `FIB` = `core/shared/src/main/scala/cats/effect/IOFiber.scala`, `WT` = `core/jvm-native/src/main/scala/cats/effect/unsafe/WorkerThread.scala`, `SR` = `kernel/jvm-native/src/main/scala/cats/effect/kernel/SyncRef.scala`, `P8` = `CatsEffectInLean/Proofs/Phase8/`.

## Summary

| # | Entry | Status | MIRROR | PROPERTY | SETTLED | Wrong function | Verdict |
|---|---|---|---|---|---|---|---|
| 1 | `core.IO.timeoutTo.uncancelableNoFallback.pos` (restated again) | open | yes | yes (`PlainInput` only in the third conjunct; N2) | open | always error, never run, never return, different value: fail it (kernel/argument); run twice: argument (N3); **always fatal, always uncaught: fail it (kernel)**; aborted: model-only | **FAITHFUL** (statement) |
| 2 | `core.IOLocal.update.errorValue` (new) | refuted (CE-0144) | yes | yes | yes | fixed twin meets it on the input; always error, never call `f`, always fatal, always cancel: fail it (kernel) | **FAITHFUL** |
| 3 | `core.IOLocal.modify.errorValue` (new) | refuted (CE-0144) | yes | yes | yes | fixed twin meets it on the input (both cases); wrong functions by the shared `ErrorValueWith` (checked for `update`) | **FAITHFUL** |
| 4 | `core.IODeferred.completeOnceWakesAll` (citation) | open | yes (review 28 N2 fixed) | unchanged | open | unchanged | FAITHFUL stands |
| 5 | `std.Queue.Concurrent.seqSpec` (note) | open | unchanged | unchanged | open | unchanged | last verdict stands (note accurate; N7) |
| 6 | `std.Queue.Async.seqSpec` (note) | open | unchanged | unchanged | open | unchanged | last verdict stands |

"Unchanged": `prop`, `rows`, `status`, `thm` of rows 4–6 did not change (`git diff 9e3c034..8cebcfa -- CatsEffectInLean/Registry.lean`: only `note` text for these rows).

This batch: 3 rows judged (1 restated, 2 new): 3 FAITHFUL (1 open, 2 refuted). 3 rows with note-only changes keep their last verdict.
Audit (recounted from both registries, `status :=`): 124 entries, 7 proven, 23 refuted, 94 open (`Registry.lean` 110: 2/19/89; `RegistryHeavy.lean` 14: 5/4/5). New bug record: CE-0144.
Blockers: none. Gate batch 8.9: **PASS on conditions C1, C2** (section 7).

---

## 1. Track N4: `core.IO.timeoutTo.uncancelableNoFallback.pos` (review 28 C2)

### MIRROR

- Same root, mirror and harness as batches 27–28 (`Timeout.timeoutToIO`, `IOS:850-860`; `HLam`, `HEnv`; not changed in this range). The new conjunct uses only the observation summary. Citations of the new text re-checked at `v3.7.1`: `Local` `IOS:2318-2321`; `IO.never` `IOS:1560`; `FIB:1058-1063` (case 22). Correct.
- Answer: **yes**.

### PROPERTY

- New conclusion: `token 0 ∧ SourceOutcome env k o ∧ (PlainInput env body → isFatalOrUncaught o.summary = false)`. The first two conjuncts are unchanged and keep no new hypothesis. The third conjunct is option (b) of review 28 C2: a companion for ordinary inputs inside the same row.
- `PlainInput` (the reviewer flag). Three parts:
  1. No user call throws a fatal error, and the body and every returned program contain no fatal `Error`. This is the ordinary-input restriction that `AGENTS.md` asks for ("If only an exotic input refutes a property, also state and settle the property for ordinary inputs"): a fatal throw of user code must end the run `fatal` (`FIB:282-285`, `onFatalFailure`), so the claim is false without it for every `timeoutTo`.
  2. No `Local`. `IO.Local` is `private[effect]` (`IOS:2318`); user code reaches it only through `IOLocal`, whose closures are not in this row's library (`tlib` = `HLam` and `TLam` only, so `WellFormed` already excludes `LL` closures). A `Local` with a user function is not a Scala program. Excluding it is a type invariant. It also keeps CE-0144 (an independent bug) out of this row.
  3. No library closure in user programs, except the body of `IO.never` in its `IOCont`. Reason: a library closure that user code calls with an argument of the wrong type gives the model's ill-typed marker, a fatal error (`999999`); Scala types forbid that call. This is a conservative form of a type invariant. It is broader than needed: it also excludes a well-typed nested `timeoutTo` (a `TLam` closure) or `HLam.write` in the body from the third conjunct (N2). The first two conjuncts still cover these bodies.
- Does it assume away the interesting case? No. The interesting case of the third conjunct is that the `timeoutTo` machinery itself (racePair, the timer fiber, the cancel of the source, `IO.never`) produces a fatal or uncaught end. `PlainInput` constrains only user input. User code can still raise non-fatal errors, cancel itself, start fibers, sleep, use `IO.never` and never end. The quantifiers over environments, durations `d > 0`, fuel and pick lists are unchanged.
- `aborted` is not in the claim. Correct: it is a model stop (unsupported constructor or ill-typed runtime call), not a Scala behaviour (review 28 judged the same).
- Answer: **yes**.

### SETTLED

- Open. `pos_satisfiable'` now also meets the third conjunct (`fun _ => rfl`: the witness summary is `done`). `pos_plain` shows the witness input is plain (`w_plain`, `wR_plain`), so the third conjunct is not vacuous on the witness. Sound by reading.

### Wrong-function test (once per skipped summary kind, lesson of review 28)

- `fatal`: `fatalCall` (the `timeoutTo` body returns `.error {code 78, fatal}` when called with its poll) on body `IO.pure(7)`, `d = 1`, FIFO, fuel 200: summary `fatal` (`fatalCall_run`, kernel). `BreaksFatal` discharges `HEnv'`, `constProg`, `WellFormed`, `outcomes` and `PlainInput` (`w_plain _ _ rfl`, since `plainIO (pure 7) = true`), and `breaksFatal_not_concl` derives `False` from the third conjunct (`h.2.2.2.2.1` is `PlainInput`, `h.2.2.2.2.2` the fatal summary). Sound by reading. **fails it.**
- `uncaught`: `uncaughtCall` (returns `.local (.user 0)`; user id 0 throws): summary `uncaught` (`uncaughtCall_run`, kernel). **fails it.** The wrong program is not plain, but `PlainInput` is about the user input, not the `timeoutTo` code, so this is the right check.
- `aborted`: model-only, ill-typed; no Scala `timeoutTo` produces it. Not a wrong function in the sense of section 5.
- A wrong `timeoutTo` that throws fatal only when the timer wins: rejected by argument (a plain body `IO.sleep(5)` with `d = 1`; the third conjunct holds for every run).
- The other classes of review 28 still fail it (kernel `errCall_breaks`, `unitCall_breaks`, `neverCall_breaks`; different value by `eraseH`). Run the source twice: still by argument only (review 28 N3 not done; N3 below).
- `mirror7_run` (unchanged) shows the mirror meets the conclusion on the wrong-function input.

Verdict entry 1: **FAITHFUL** (statement; open). Review 28 C2 is **closed**.

### Smoke

Counts copied from the track N4 note, not re-run: `tosmoke 200000 0` and `100000 7000000`: 225,123 plain runs with `d > 0`, 0 token violations, 0 misses, 0 fatal or uncaught; the always-fatal and always-uncaught wrong `timeoutTo` break all 225,123. Real library `SmokeOutcome.scala 1500 0 fatal`: 0 misses, 0 fatal; the always-fatal wrong `timeoutTo` breaks (`StackOverflowError` reported as "other").

## 2. Track N4: `core.IOLocal.update.errorValue` and `core.IOLocal.modify.errorValue` (CE-0144)

### MIRROR

- `Model/IOLocal.lean` mirrors each operation as one `IO.Local` with the function body of `IL`: `get` `IL:152-153`, `set` `:158-159`, `reset` `:164-165`, `update` `:170-171`, `modify` `:179-183`, `getAndSet` `:195-196`, `getAndReset` `:208-209`, `apply` `:285`, `IOLocalImpl.getOrDefault`/`set`/`reset` `:304-309`. All citations correct at `v3.7.1`. `updateF` calls `f` on `getOrDefault`, then `updated` (same order as `set(state, f(getOrDefault(state)))`); `modifyF` destructures the pair (`val (a2, b) = f(...)`). A throw of `f` is a throw of the `Local` function. `f` is called through the user dispatcher, so it can raise, emit and read the heap.
- Run loop: `Model/Step.lean:1102-1109` (not changed in this range): `.local f` → `callUser`; `.throw e` → `uncaught e` (no `try`), which mirrors `FIB:1058-1063` (`val (nextLocalState, value) = cur.f(localState)` outside any `try`). I checked the other user-code calls of `runLoop` (`FIB:280-286`, `:341`, the `Blocking` paths `:1020-1045`): each has a `try`. So `Local` is the only one, as the semantics note says.
- Real runtime: `WT:376-379` (`try fiber.run() catch { case t if UnsafeNonFatal(t) => pool.reportFailure(t) ... }`): the fiber is dropped. The model stops the whole run with `uncaught` (track flag). For the refutation input (one fiber, the root throws) both end without `Errored(e)`: the model with `uncaught`, the real runtime with no outcome (hang). So the difference does not change the refutation (N4 for later rows).
- Encoding: `apply`'s thunk allocates an unused `Ref` cell to get a fresh identity. Not Cats Effect code; it shifts the numbers of later `Ref` cells, which Scala cannot observe. Acceptable (stated in the module doc).
- Namespace 154 (track flag): `LL` uses tags 0–8; the proof-only fixed-twin closures `FK` use tags 20–22 of the same namespace. `LL.ofFields` returns `none` for 20–22 and `FK.ofFields` for 0–8, so the decoders do not collide; `disp` tries `LL` first. Correct, but a shared namespace should be recorded in the allocation note (N5). Namespace 153 is used by `DeferredOnce` (batch 8.8); 154 is the second of the batch 8.9 allocation. Fine.
- Answer: **yes**.

### PROPERTY

- Sources: (a) twin `Ref#update`/`modify` (`Ref.scala:99`, `:104`; `SR:65-72`, `:86-95`: `F.delay`, so a throw of `f` is the error of the effect) and (b) the run-loop invariant (user-code exceptions become `Errored`). Both are valid sources. The module doc says `IOLocal#update` is "documented with the same words": `Ref` says "the supplied update function" (and adds retries), `IOLocal` "the given update function" (`IL:168`). Nearly the same words (N6).
- `ErrorValueWith`: for every environment with the mirrored `IOLocal` closures (`HEnv`), every `k` that returns `l.update(f)` (`OpK`), every even `f`, default `d`, fuel and pick list: a pure `f` that returns `w` gives `Succeeded(res w)`; a pure `f` that throws a non-fatal `e` gives `Errored(e)`. The two antecedents are the two shapes of a pure `f`; they are cases of the conclusion, not hypotheses that remove the interesting input. Fatal throws of `f` are not claimed (correct: a fatal throw ends in `onFatalFailure` anyway). User `f` is even (a library closure as `f` is ill-typed in Scala). No other hypothesis. Answer: **yes**.
- Public API: `IOLocal.apply`, `update`, `modify` are public (`IL:285`, `:170`, `:179`). Reachable. `lens` is not mirrored; the bug record names it from the real-library scenario (C) only.

### SETTLED

- `updateErrorValue_refuted : ¬ updateErrorValue` and `modifyErrorValue_refuted : ¬ modifyErrorValue`: the theorem types are exactly the negations of the registered `prop`s. Both use `refute_throw` with `wEnv IOLocal.opIO i (.throw e5)`, `d = 3`, fuel 100, empty pick list: `update_throw_run`/`modify_throw_run` (`decide +kernel`) give summary `uncaught e5`, and `uncObs.summary ≠ done (errored e5)`. Hypotheses discharged by `w_henv`, `w_opk`, `w_f`. Sound by reading. No forbidden construct (`check_forbidden.py` exit 0; no `native_decide`, `implemented_by`, `ofReduceBool`).
- Bug record and reproducer: see section 3. Answer: **yes**.

### Wrong-function test (for a refutation: does a correct implementation meet it, and does the statement reject broken ones?)

- Fixed twin `fixedOp` (`get.map(f).flatMap(set)`; `modify` with a pair continuation): `Errored(e5)` on the throw input and the same `Succeeded` as the mirror on the returning input (`fixed_*_run`, `mirror_*_ret_run`, kernel). So the refutation is caused by the missing `try`, not by the statement. Only one input, not a proof of `ErrorValueWith fixedOp`; acceptable for a refuted row (as in earlier batches).
- `wrong_err` (always error), `wrong_skip` (never calls `f`), `wrong_fatal` (always fatal), `wrong_cancel` (always cancel): each `¬ ErrorValueWith _ 3 updRes` by a kernel run. The `modify` row shares `ErrorValueWith`; the wrong functions are checked for index 3 only. A broken `modify` that drops `b` fails the returning case by the same mechanism (`mirror_modify_ret_run` shows the case is reached). **pass**.

Verdict entries 2 and 3: **FAITHFUL** (refuted, CE-0144).

## 3. CE-0144 bug record and reproducer

- Required fields present: `id`, `title`, `priority` (medium), `kind` (crash), `area`, `files`, `functions`, `summary`, `likelihood`, `maybe_intended`, `reproducer`, `output` (v3.7.1 and series/3.x), `expected`, `promised_by`, `cause`, `possible_fix`, `duplicates` (with queries), `lean`.
- `files` citations at `v3.7.1`: `FIB:1058-1063`, `FIB:280-286`, `IL:170-171`, `IL:179-183`, `IL:241`, `WT:376-378` correct. Slip: "IOLocalLens :312-341": the class is at `IL:315-343`; `:312` is the line in `IOLocalImpl.lens` that builds it (N1). `maybe_intended` cites `IL:333` ("our getters and setters are pure"): correct. `promised_by`: `Ref.scala:99`, `:104`, `SR:65-72`, `:86-95`, `IL:167-183` correct.
- Likelihood (medium) and `maybe_intended` (possibly; the lens comment suggests total functions; no Scaladoc on exceptions): honest. The severity text (silent hang, finalizers skipped) matches the reproducer scenarios.
- Duplicates: queries recorded (7 issue queries, 2 PR queries, one broad `IOLocal` read). My own read-only checks (`gh search issues --repo typelevel/cats-effect` "IOLocal throw", "IOLocal update exception", "Local exception run loop"): 0 results. Agrees.
- Reproducer `reproducers/CE-0144/Repro.scala`: pinned `cats-effect:3.7.1`; scenarios (A)–(E) and twins T1, T2; the last `println` is `REPRODUCED CE-0144` or `NOT REPRODUCED CE-0144`, then `sys.exit(0)`; stderr is silenced, so the last stdout line is the verdict. The twin T2 (`l.get.flatMap(x => l.set(thrower(x)))`) throws inside a `flatMap` function, which has a `try`: a correct control. Recorded outputs on v3.7.1 and series/3.x (`3.7.1-89-de84c01`) end with `REPRODUCED CE-0144` (copied from the record, not re-run).

## 4. Track N4: difftest ops and the `uncaught` outcome

- Scala side: `Prog.LocalNew`/`LocalOp` call the real `IOLocal` API (`IOLocal(v)`, `get`, `set`, `reset`, `update`, `modify`, `getAndSet`, `getAndReset`). `localFn` notes a throw of the user function and rethrows it unchanged (observation only). `runTask` catches an exception that leaves a task and notes it; the replay stops with `{"t":"uncaught"}` after that step; the TestControl loop checks `escaped` before `results`.
- Lean side: `Translate.lean` maps `localNew` to `.map (applyIO v) localHandle` and `localOp` to `IOLocal.opIO i r d x` (`.as(VUnit)` for `set`, `reset`, `update`), the same index order as `Json.LocalOps`; `Env.lean` dispatches namespace 154 to `IOLocal.call` with the difftest function `localPureFn` (`asPair` for `modify`: a `TypeError` on a non-pair, as `Interp.asPair`); `Replay.lean` prints `Summary.uncaught` as `{"t":"uncaught","code":…}`.
- Faithful for the observed prefix. Limit (track flag): both sides stop at the first escape, so what the real runtime does after it (other fibers continue; joiners of the dropped fiber wait forever) is not compared and not modelled (N4). The fixed case `iolocal-child-throws` shows the convention: the child throws, the run stops.
- Agreement (copied from the track note, not re-run): 60,000 of 60,000 cases, 3 seeds, 52,391 with `localNew`/`localGet` (above 17,400 per seed); every op above 17,000 uses. Fixed cases: 15 replay agree; 14 TestControl copies unsupported in Lean (they run on the Scala side only). This meets the 50,000-case rule for the new ops.

## 5. Track Q4: family chains (FamChain, FamSymRun, QueueFam)

- `FChain Tr P F G`: every family except the last meets `Tr`, and for every frame `w` with `P w` one `MStep` goes from `F w` to the next family at `w`. `FChain.mchain` gives an `MChain` at each frame with `P`. Transparency: `TrC F` says `F` at frame `⟨φ'.rt, φ'.cbs, φ'.fs, ownC φ.H φ'.H⟩` equals `setC (F φ) φ'` for all `φ, φ'`: the family depends on the shared fields only through the frame, and the child-owned heap fields (`refs`, `out`, `deferreds`) stay with the child. `TrR`: the root owns no heap field while the child is live, and the table is the two entries of the frame. Both state what the track claims.
- Fixed versus free parts (review 28 N4): in `cBV`, the child entry shape (`childF φ.rt φ.cbs`) and the one state cell `refs = [sv]` are fixed; resume tag, entry callbacks, fiber table and the rest of the heap (including `ready`, `trace`, `conts`, `handles`) are free (frame). `TrR` fixes a two-entry table `[g, c]` with the root at index 0. The module doc says this ("the fixed parts of each segment are the child-owned fields; all other fields are free"); with `childF` and the two-entry table also fixed, it is accurate for the harness. Review 28 N4 and N5 (`ready`, `trace` in the shared frame) are addressed.
- Cuts at allocations: a state that stores `conts.length` or `handles` is not transparent, so the chain is cut there and the next part takes `c`/`hd` free with `HasCell c` (`H.conts[c]? = some cellC`). Correct and honest.
- The `regR` flag (`outcome := none`): `jpB_F` has the precondition `w.c.outcome = none`, and `regR` writes `{ w.c with outcome := none, callbacks := … }`, as `joinReg` does. Under the precondition this equals `w.c` with the new callback, and the chain only claims steps for frames with `P`. Not a weakening. But: `P` must hold at **every** step of the chain. If the child finishes between two root steps of `jp3 → jp5`, `w.c.outcome ≠ none` and that preemption is not on this chain; it must go to the done-during-join paths, which are listed as missing. The same for `HasCell c`: the coupling invariant must state that the other fiber never writes cell `c` (N7).
- `ConcAny` (`Props/Phase7/Queue.lean:424-425`) = `ConcKeep ∨ …`, and `ConcKeep` has `1 ≤ cap` for `boundedConc`: the `boundedConc 0` path is outside the row. Review 28 N5 (second half) closed.
- Count: 11 non-blocking child ops (`offer_room`, `tryOffer_room`, `tryOffer_full_bounded`, `take_some`, `tryTake_some`, `tryTake_none`, `size`, `offer`/`tryOffer` full dropping and circular) plus 6 blocking parts = the "17 chains" of the note; plus 3 root join chains (`jpA_F`..`jpC_F`) and 4 `aux` lemmas. Matches.
- `FamSymRun.lean` (`import Lean`): the tactics build proof terms (`And.intro`, `Eq.refl` via `isDefEq`, `mkExpectedTypeHint`) that the kernel checks; no `addDecl`, axiom, `ofReduceBool` or `skipKernelTC` (`grep`). `fuelFix` replaces recursive `partial` helpers. Placement: all three modules are in `HeavyProofs` (`lakefile.lean`) and `heavyModules`; `heavy_closure.py --matrix` lists none of them as a matrix entry, so they are built in the aggregate "Heavy proofs audit" job (combining roots).
- Registry notes of rows 5–6: accurate (what is solved, what is missing, "Open"). Last verdicts stand.

## 6. Review 28 conditions and CI (state at 2026-12-15 17:22 UTC)

| Run | Workflow | Commit | State |
|---|---|---|---|
| `49561711175` | CI | `20f9b8e` | cancelled (superseded) |
| `49564399811` | CI | `9e3c034` | cancelled (superseded) |
| `49579829310` | CI | `c10be6e` (contains `20f9b8e`) | in progress: "Lean build and proof checks" success, all "Heavy module" matrix jobs success, "Difftest runner (Scala)", inventory, wiki lint, forbidden escapes success; "Heavy proofs audit" (aggregate: `QueueChild`, `QueueSegs`, `FamChain`, `FamSymRun`, `QueueFam`) in progress |
| `49600878328` | CI | `8cebcfa` | pending |
| `49555466426` | Paranoid (heavy), sharded | `71bcf4a` (branch `track-k2`) | in progress (one shard left: "Kernel con-ron, shard 4") |

- **C1 (review 28) open**: no finished CI run contains `20f9b8e` (its own run and the run on `9e3c034` were cancelled). The run on `c10be6e` is green so far except the aggregate audit job. Replaced by the new C1 (`8cebcfa`).
- **C2 (review 28) closed**: section 1.
- **C3 (review 28) open**: no paranoid run on a commit with `20f9b8e`; the K2 sharded run on `71bcf4a` is not finished and the K2 workflow is not merged. Replaced by the new C2.
- Review 28 N1 (keep `SourceOutcome`): done. N2: done (`Deferred.scala:33-41`, `:245-254`). N3: not done (N3 below). N4, N5: done (section 5). N6: the track N4 note records the self-test (51.1 s, ok) and the Scala tests; the order of checks and push is not recorded, so I cannot confirm it from the repository.

## 7. Gate judgment

**Batch 8.9: PASS on conditions C1, C2.** No blocker. Track N4 closed review 28 C2: the `.pos` row now rejects a `timeoutTo` that always throws a fatal error or ends uncaught (kernel), and its new hypothesis `PlainInput` is an ordinary-input and type-invariant restriction of the third conjunct only; the row is FAITHFUL (open). Track N4 also found CE-0144 by comparing the `try` pattern of the run loop: the mirror, statement, refutation, fixed twin, wrong functions, difftest (60,000 cases), bug record and reproducer meet sections 1–6 of `AGENTS.md`. Track Q4 added family chains that answer the frame problem for the child ops and the root join, with an honest list of what is missing. No queue row changed status.

## Blockers

None.

## Conditions

- **C1** (batch 8.9 gate; replaces review 28 C1): CI green on `8cebcfa` (run `49600878328`) or on a later docs-only commit that contains it: "Lean build and proof checks" (`Model/IOLocal`, `IOLocalThrow`, restated `TimeoutUncancelable`), "Difftest runner (Scala)" (the `IOLocal` interpreter and `uncaught` outcome), "Heavy proofs audit" (the aggregate job that builds `QueueChild`, `QueueSegs`, `FamChain`, `FamSymRun`, `QueueFam`), inventory and wiki checks. If a job fails for memory or time, report it with the log line; do not change a gate.
- **C2** (replaces review 28 C3): one `paranoid.yml` run and one sharded `paranoid-heavy.yml` run (after the review of the track K2 workflow) on a commit that contains `8cebcfa`; record each kernel's result in `raw/`. A kernel that rejects a constant is a blocker. A coverage-check failure or a timeout: record it with the log line; fix the tool, not the check.

## Notes

- N1 (low): `bugs/CE-0144.yaml` `files`: "IOLocalLens :312-341" should be `IOLocal.scala:315-343` (`:312` is the call site in `IOLocalImpl.lens`).
- N2 (low): `PlainInput` excludes every library closure in user programs, so the third conjunct of `.pos` does not cover a body with a well-typed nested `timeoutTo` or `HLam.write`. A narrower hypothesis ("no library closure is called with an argument of the wrong type") would keep them. Record the limit in the registry note.
- N3 (low, carried from review 28 N3): add a kernel `twiceCall_breaks` for "run the source twice", and state in the `.pos` note that `out`, `refs` and `reports` are not compared.
- N4 (medium for later rows): the model stops the whole run at an uncaught exception; the real runtime drops only that fiber (`WT:376-379`) and other fibers continue. The difftest stops both sides at the first escape, so post-escape behaviour is not validated. A later property about programs where a non-root fiber can throw in a `Local` must not draw conclusions from the `uncaught` summary; model the dropped fiber (remove it, keep the others running) before such a row.
- N5 (low): namespace 154 is shared by `LL` (tags 0–8, `Model/IOLocal.lean`) and the proof-only `FK` (tags 20–22, `Proofs/Phase8/IOLocalThrow.lean`). No collision today; record the tag split where namespaces are allocated, or give `FK` its own namespace.
- N6 (low): `Props/Phase8/IOLocalThrow.lean` says `IOLocal#update` is documented "with the same words" as `Ref#update`; they are nearly the same ("given" vs "supplied"; `Ref` adds retries). Say "nearly the same words".
- N7 (medium for the queue rows): the coupling invariant must keep the chain preconditions true across preemptions: the other fiber never writes cell `c` (`HasCell c`), and a child that finishes during `jp3 → jp5` (`w.c.outcome ≠ none`) is routed to the done-during-join paths, not to `jpB_F`.
- N8: confidence 0.85. Facts come from reading code, diffs and `gh` output, not from a build. CI on `8cebcfa` was pending and the aggregate audit job on `c10be6e` was in progress. Smoke counts, difftest agreement, reproducer outputs and the self-test time are copied from the track notes, not verified.

## Metrics

- This batch: 3 rows judged: 3 FAITHFUL (open: `core.IO.timeoutTo.uncancelableNoFallback.pos`; refuted: `core.IOLocal.update.errorValue`, `core.IOLocal.modify.errorValue`). 3 rows with note-only changes keep their last verdict.
- Phase 8 (reviews 21–29): 31 distinct rows judged: 31 FAITHFUL (4 proven, 11 refuted, 16 open), 0 HOLLOW.
- Registry (all phases): 124 entries; 7 proven, 23 refuted, 94 open (recounted).
- Bug records: CE-0144 new (CE-0145..CE-0159 unused).
- Difftest (from the track note): 60,000 cases, 3 seeds, all agree, 52,391 with `IOLocal`. Smoke: `tosmoke` 225,123 plain runs with `d > 0`; `SmokeOutcome.scala` 1500 runs.
