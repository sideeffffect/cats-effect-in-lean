# Review batch 30 (2026-12-15): Phase 8 batch 8.10 gate (tracks N5 and Q5)

Reviewer: independent agent. It did not write the code. It read the diff `7fce046..67b463b` (`Registry.lean`, `RegistryHeavy.lean`, `lakefile.lean`, `CatsEffectInLean.lean`, `inventory/inventory.csv`, `.github/workflows/ci.yml`, `bugs/CE-0145.yaml`, `reproducers/CE-0145/Repro.scala`, `difftest/py/gen.py`, `difftest/py/typecheck.py`, `difftest/cases/resthrow.jsonl`), `Props/Phase8/ResourceThrow.lean`, `Proofs/Phase8/ResourceThrow.lean`, `Model/Resource.lean` (`cloCall`, `Res`, `AllocFn.make`), `Model/ResourceUse.lean` (`allocatedIO`, `UEnv`), `Model/ResourceFixed.lean` (doc, `thenK`), `Model/Outcomes.lean` (`outcomes`), `Proofs/Phase8/QueueFam2.lean`, `Proofs/Phase8/FamFrame.lean`, `Proofs/Phase8/QueueSpecSteps.lean`, `Proofs/Phase8/QueueFam.lean` (`jpA_F`..`jpC_F`, `regR`), `Proofs/Phase8/QueueSegs.lean` (`jp1`..`jp8`), `Proofs/Phase8/FamChain.lean` (`FChain`), `Proofs/Phase8/FamSymRun.lean` (doc, step loop), `Model/SchedP.lean` (`preemptRun`), `Proofs/Phase8/SingleFiber.lean` (`yieldX`), `Props/Phase7/Queue.lean` (`specOp`, `specRun`, `SeqSpec`), the raw notes of tracks N5 (notes and audit) and Q5, the wiki changes, and the Scala source at `v3.7.1` (`~/Projects/cats-effect`, read only, HEAD `eb0cc258` not changed). It did not run a build, Lean, a test, sbt, scala-cli or a smoke tool. Read-only commands only: `git log`/`git diff`/`git show`/`git merge-base` (also on the remote refs `origin/series/3.7.x` and `origin/series/3.x` of the Cats Effect checkout, without a checkout); `gh run list`/`gh run view` on this repository; `gh search issues`/`gh search prs` on `typelevel/cats-effect`.
Reviewed commit: `67b463b`. Range: `7fce046..67b463b` (track Q5 `8424899`, `326a489`, `8090c36`; track N5 `94e4a5e`; merge `67b463b`).
Rubric: `AGENTS.md` sections 5 and 6 (MIRROR, PROPERTY, SETTLED, wrong-function test; when unsure, the answer is no); decisions 27, 53, 58; review batch 29 (conditions C1–C2, notes N1–N8).
Abbreviations: `RS` = `kernel/shared/src/main/scala/cats/effect/kernel/Resource.scala`, `MC` = `kernel/shared/src/main/scala/cats/effect/kernel/MonadCancel.scala`, `IOS` = `core/shared/src/main/scala/cats/effect/IO.scala`, `FIB` = `core/shared/src/main/scala/cats/effect/IOFiber.scala`, `P8` = `CatsEffectInLean/Proofs/Phase8/`.

## Summary

| # | Entry | Status | MIRROR | PROPERTY | SETTLED | Wrong function | Verdict |
|---|---|---|---|---|---|---|---|
| 1 | `kernel.Resource.allocated.releaseOnError` (new) | refuted (CE-0145) | yes | yes (pure acquire and emitting release are witness-class restrictions; N5) | yes | fixed twin (PR #4630 shape) meets both cases on the input; always error, always cancel, never call `f`: fail it (kernel); never release: the v3.7.1 refutation; always release: case 1 (argument) | **FAITHFUL** |
| 2 | `std.Queue.Concurrent.seqSpec` (note) | open | unchanged | unchanged | open | unchanged | last verdict stands (note accurate) |

"Unchanged": `prop`, `rows`, `status`, `thm` of row 2 did not change (`git diff 7fce046..67b463b -- CatsEffectInLean/Registry.lean`: only `note` text).

This batch: 1 row judged (new): 1 FAITHFUL (refuted). 1 row with a note-only change keeps its last verdict. Four inventory rows moved `todo` → `modelled` (section 1, MIRROR): all four are covered.
Audit (recounted from both registries, `status :=`): 125 entries, 7 proven, 24 refuted, 94 open (`Registry.lean` 111: 2/20/89; `RegistryHeavy.lean` 14: 5/4/5). New bug record: CE-0145.
Blockers: none. Gate batch 8.10: **PASS on conditions C1, C2** (section 6).

---

## 1. Track N5: `kernel.Resource.allocated.releaseOnError` (CE-0145)

### MIRROR

- `allocatedCase`, case `Allocate` with a `Frame` (`RS:485-513`): `Model/Resource.lean` `cloCall`, `Clo.allocK`. For `head :: tail` with a `poll` value it calls `r.bind head b` first; `.error e` → `throwR e`, before `applyRel r v rel exitCanceled` and before the `onCancel`/`handleErrorWith (onErrorH rel)` frames are built. This is the order of `RS:507-510`: `continue(head(b), tail, rel2)` is the strict argument of `poll(...)`, evaluated before `.onCancel(rel(ExitCase.Canceled))` (`:509`) and `.onError { ... }` (`:510`). `rel2 = RelFn.guarantee rel release` mirrors `:490`; `[]` → `F.pure((b, rel2))` mirrors `:505`. Correct.
- The thrown value becomes the error of the enclosing `flatMap`: `.flatMap p k` with `k = allocK` (`cloCall`, `allocBody`); the user dispatcher's throw is the run loop's `flatMap` error, as `FIB:398-405` (`try f(v) catch ... failed(t, 0)`). Correct.
- `allocated` (`RS:550-552`): `allocatedIO` = `.uncancelable (ULam.allocatedBody res)`, `allocatedK` = `{ case (b, fin) => (b, fin(ExitCase.Succeeded)) }`. Existing Phase 5/6 mirror, not changed in this range.
- Inventory rows:
  - `kernel.Resource.allocatedCase` (`RS:464`): mirrored as above (already `modelled` by `kernel.Resource.eval.preservesUncancelable`; the new entry is added). Yes.
  - `kernel.Resource.allocated` (`RS:550`): `allocatedIO`. Yes.
  - `kernel.Resource.make` (`RS:900`): `Res.make` = `.allocate (.make acq rel)`; `AllocFn.make` documents the chain `make` → `apply` (`:826-832`) → `applyCase` (`:849-850`) → `applyFull`, and `cloCall` builds `acquire.map(makePair).map(applyPair)`, where `makePair` calls `release(a)` inside the `map` (`:902`: `acquire.map(a => a -> release(a))`). Yes.
  - `kernel.Resource.flatMap` (`RS:388`): `Res.flatMap r f = .bind r f` (`Bind(this, f)`, `:389`). Yes (a constructor; the behaviour is in the interpreters, which the entry uses).
- Citations at `v3.7.1` checked: `RS:156-196` (`fold`), `:207-208` (`use`), `:388-389`, `:396-397` (`map`), `:464-531`, `:485-513`, `:507-510`, `:518-523`, `:533-549` (Scaladoc), `:550-552`, `:900-902`; `MC:447-455` (`bracketFull`, comment at `:451-452`). All correct. The wiki article cites `:503-511` for the same site (N1).
- Answer: **yes**.

### PROPERTY

- Sources: (c) the Scaladoc of `allocated` (`RS:537-538`: "If the outer `F` fails or is interrupted, `allocated` guarantees that the finalizers will be called"); (a) twin interpreter `fold` (`use`), which calls `head(a)` inside the `use` function of `F.bracketFull` (`RS:174-179`), and `MC:451-453`, which defers `use` for exactly this reason. Both are valid sources.
- `ReleaseOnErrorWith`: for every `REnv`, every `a rl f g t v`, every fuel and pick list (`outcomes`, one fiber): if `acquire a = IO.pure(v)` and `release(v) = IO.delay(g)` with `g` pure and emitting `t` (`EmitRelease`), then (1) `f(v) = Resource.pure(w)` gives `Succeeded((w, _))` and no output; (2) `f(v)` throws non-fatal `e` gives `Errored(e)` and output `[t]` (the release ran exactly once).
- The two antecedents on `f` are the two shapes of a `REnv.bind` function (a pure Lean function returns a resource or an error). Cases of the conclusion, not hypotheses that remove the interesting input.
- Track flag: the pure acquire and the emitting release. They are not documented preconditions of `allocated`. They are restrictions of the input class that make the observation exact (`o.out = [t]` needs an acquire with no output). They do not touch the interesting case: the interesting input is a `flatMap` function that throws after an acquire, and `f` is free. For a refuted row, a narrower antecedent makes the refutation stronger: the bug exists on the simplest acquire and release. Any general form of the statement (any acquire, release counted by its emissions) implies this one on these inputs, so its negation follows from the refutation. I accept it for a refuted row. A later **proven** companion (for a fixed twin) would need the general form (N5).
- Fatal throws of `f` are not claimed (correct: a fatal throw goes to `onFatalFailure`).
- Case 1 is a real part of the promise ("if the outer `F` succeeds, it's up to the user"): the release must not run on success. It also gives the statement its power against "always error" and "always cancel".
- Public API: `Resource.make`, `flatMap`, `map`, `allocated`, `attempt`, `Hotswap#swap` are public. Reachable.
- Answer: **yes**.

### SETTLED

- `allocatedReleasesOnError_refuted : ¬ allocatedReleasesOnError`: the theorem type is exactly the negation of the registered `prop`. `refute_throw` instantiates the statement at `wR (.error e5)`, `0 0 4 3 101 (.nat 1)`, discharges the hypotheses with `w_acq`, `w_emit` (`rfl`), the pick-list side condition (`by simp` on `[]`) and the run `mirror_throw_run` (`decide +kernel`: `Errored(UserError(5))`, output `[]`), then `hne` (`by simp [leakObs]`: `[] ≠ [.nat 101]`). Sound by reading. No forbidden construct in the two files (`native_decide`, `sorry`, `implemented_by`, `ofReduceBool`: none).
- Bug record and reproducer: section 2. Answer: **yes**.

### Wrong-function test (refutation: does a correct implementation meet it, and does the statement reject broken ones?)

- Fixed twin (`fixedEnv`, `fixedRoot`): `allocated` over `allocatedCaseFixed` (`Model/ResourceFixed.lean`: `(poll(F.unit) >> continue(head(b), tail, rel2)).onCancel(..).onError(..)`, `continue` inside the `flatMap` lambda `FClo.thenK`). I checked the shape against `origin/series/3.7.x` (`RS:506-509` there: `(poll(F.unit) >> continue(head(b), tail, rel2))`), which contains `2f9420145f` (merge of PR #4630). `fixed_throw_run`: `Errored(e5)` and `[101]`; `fixed_ret_run`: `Succeeded((7, _))`, no output (kernel). So the refutation comes from the strict argument, not from the statement. One input only; acceptable for a refuted row (as in earlier batches). The twin's wrapper keeps `fin` instead of `fin(ExitCase.Succeeded)` (a difference from `RS:552`); the statement does not look at the second component, so this does not matter.
- `wrong_err` (always `Errored(77)`), `wrong_cancel` (always canceled): rejected by case 1 on the returning input (`refute_ret`, kernel). `wrong_skip` (never calls `f`: the resource code holds only `make`): `Succeeded` on the throwing input, rejected by case 2 (kernel). Never release: the v3.7.1 mirror itself. Always release (also on success): case 1 requires `o.out = []` (argument, not run). **pass**.

Verdict entry 1: **FAITHFUL** (refuted, CE-0145).

## 2. CE-0145 bug record and reproducer

- Required fields present: `id`, `title`, `priority` (medium), `kind` (resource-leak), `area`, `files`, `functions`, `summary`, `likelihood`, `maybe_intended`, `reproducer`, `output` (v3.7.1, series/3.x, and series/3.7.x), `expected`, `promised_by`, `cause`, `possible_fix`, `duplicates` (with queries), `lean`.
- `files` citations at `v3.7.1`: all correct (section 1). The `functions` list (`attempt` `:740`, `race` `:335`, `onCancel` `:591`, `guaranteeCase` `:597`, `evalOn` `:706`, `Resource.uncancelable` `:1086-1089`) matches the `allocatedCase` call sites I found with `grep`.
- Public API: yes (scenarios A–D use only public methods).
- `likelihood` (medium) and `maybe_intended` ("Unlikely"): honest. The trigger (`map(conn => new Client(conn))` with a validating constructor) is ordinary code; the record also says that code in pure FP style (`Resource.raiseError`) is safe.
- PR #4630 claim (track flag), checked read only on the local remote refs (fetched 2026-12-14): `2f9420145f` ("Merge pull request #4630 from reardonj/4627-eval-cancelation", 2026-10-12) is an ancestor of `origin/series/3.7.x` (`518f1bd085`) and **not** of `origin/series/3.x` (`afba151302`); `v3.7.1` is an ancestor of `2f9420145f`. On `origin/series/3.x` the site is still `poll(continue(head(b), tail, rel2))` (`RS:508`). On `origin/series/3.7.x` it is `(poll(F.unit) >> continue(...))`; cats `>>` takes its argument by name, so `head(b)` runs inside the `flatMap`. The claim is correct.
- Duplicates: queries recorded (11 issue queries, 2 PR queries, 10 PRs read). My own read-only checks: `gh search issues --repo typelevel/cats-effect` "allocated flatMap throws release", "allocatedCase leak", "Resource map exception release": 0 results each; `gh search prs` "allocatedCase throw": 0 results. Agrees. The record correctly lists PR #4630 and issue #4627 as related (same line, different defect; CE-0002).
- Reproducer `reproducers/CE-0145/Repro.scala`: pinned `cats-effect:3.7.1`; scenarios (A)–(D) leak, twins T1 (`use_`) and T2 (`Resource.raiseError`) release; the last statement of `main` prints `REPRODUCED CE-0145` or `NOT REPRODUCED CE-0145`. Recorded outputs: v3.7.1 and series/3.x end `REPRODUCED CE-0145`; series/3.7.x (snapshot with PR #4630) ends `NOT REPRODUCED CE-0145` (copied from the record, not re-run).
- `status: draft`: consistent with earlier records.

## 3. Track N5: audit of user-code calls, difftest, CI file lists

### Audit note (`raw/project-decisions/2026-12-15-phase8-track-n5-audit.md`)

- Run-loop table spot-checked at `v3.7.1`: `FIB:280-286` (Delay), `:325-331` (Map), `:399-405` (FlatMap), `:570-576` (Uncancelable), `:760-767` (IOCont), `:1058-1063` (Local, no `try`), `:1366-1375` (`scheduleOnForeignEC`, only `RejectedExecutionException` caught), `:1099-1102` (`done`). Correct.
- `Supervisor.apply(await, checkRestart)` is `private[std]` (`std/.../Supervisor.scala:131-134`); `Dispatcher` passes `always` (`Dispatcher.scala:250-254`). Not reachable: correct.
- `IOS:523-530` (`guaranteeCase`: `finalizer(Outcome.canceled)` built at `:525`), `IOS:1826-1830` (`bracketFull`), `MC:365-370` (kernel `guaranteeCase`, `fin(Outcome.canceled)` at `:367`). Correct.
- Unfiled candidates:
  - X1 (`evalOn` with an `ExecutionContext` whose `execute` throws something other than `RejectedExecutionException`): exotic input; the drop on `RejectedExecutionException` is commented as deliberate (`FIB:1370-1374`). Reason valid.
  - X2 (eager `Resource.pure(a).flatMap(f)` chain, `RS:186-191`, `:518-523`): the function runs when `use`/`allocatedCase` builds the program, no resource is pending, and inside an `IO` program the enclosing `flatMap` catches the throw. Reason valid (laziness, not safety).
  - X3 (`finalizer(Outcome.canceled)` built eagerly): a finalizer that throws for `Canceled` fails every call, so it is deterministic and found by any test; `IO` and the kernel default agree (no twin divergence). Reason valid. The same class also contains `RS:509` (`rel(ExitCase.Canceled)` of a `makeCase` release, built after `head(b)` and after the acquire, so a release function that throws for `Canceled` leaks the resource) and the eager `FunctionK` call in `Resource#mapK` (`RS:404-412`, before any acquire). Neither changes the decision; add them to X3 for completeness (N2).
- Completeness: the audit covers every `IOFiber.runLoop` case, the `SyncIO` loop, the continuations, `done`, the std structures with user functions, and both `Resource` interpreters. I found no other user call without a guard that has a pending resource.

### Difftest (`gen.py`, `res_make_done`)

- `res_make_done` is used only inside the new template `tpl_res_throw` (own RNG `difftest-resthrow:{seed}:{i}`, appended part). The base generator and the other templates do not change. It replaces the acquire of the `make` directly before the throw with `pure` (30 % after a `cede`); the release stays free, and shape `any` still uses `g_res` with any acquire.
- Does it hide mismatches? No. The removed inputs are acquires that never end (`never`, `async` with no callback); the throw is then never reached, and the track note says those 3 of 600 cases agreed (succeeded → blocked). The change is a coverage fix (more cases reach the throw) for the self-test's blocked-share bound, not a filter on disagreement. The bound (25 %) was not changed.
- Agreement (copied from the track note, not re-run): 51,000 of 51,000 with the generator before `res_make_done` (seeds 161–163; `rThrow` in 44,511 cases); 18,000 of 18,000 with the final generator (seeds 171–173). The final generator draws from a subset of the old distribution for the changed part, so the 51,000 count is valid for the shapes it covers. It meets the 50,000-case rule (N3).
- `typecheck.py`: `rThrow` allowed only as the `k` of an `rFlatMap`, code checked as a bounded `Nat`. Matches the Scala side (`Ast.scala`, `Interp.scala`: a throw when the function runs).
- Sensitivity: the track's mutation (Scala `rThrow` as `Resource.raiseError`) gave many mismatches. Copied from the note, not re-run.

### `ci.yml`

- Additive only: `difftest/cases/resthrow.jsonl` is appended to the `cediff` list (Lean job) and to the `drive.py check` list (Difftest job). No job, bound or allowlist changed (`git diff --word-diff`).

## 4. Track Q5: FamFrame, QueueFam2, QueueSpecSteps

### Do the lemmas state what they claim?

- `FamFrame.pauseEntry s = { s.1.fib with resumeTag := .autoCedeR, resumeIO := some s.2 }`. This is exactly the entry that `Sched.preemptRun` (`Model/SchedP.lean:69-70`) and `SingleFiber.yieldX` (`SingleFiber.lean:58-59`) write back. Correct.
- `trC_eq`, `trC_fibers`, `trC_heap`, `trC_at`, `trR_eq`, `trR_fibers`, `trR_heap`, `trP_eq`, `trA_eq`: direct consequences of `TrC`/`TrR`/`TrP`/`TrA` at the same frame. They say what the doc says: the shared part of a transparent family state is the frame.
- `trC_resume`: `run()` of `{ pauseEntry (F w) with callbacks := cbs }` at a world `(h, fs)` continues at `F ⟨autoCedeR, cbs, fs, ownC w.H h⟩`, under `hown : ownC (F w).1.heap h = h` (the world's child-owned fields are those of the family state). The hypothesis is the one an invariant can supply (the other fiber does not write `refs`, `out`, `deferreds`). `trR_resume` (any `h`, table `[g, c]`), `trP_resume` and `trA_resume` (only `ready` differs) match their docs.
- `QueueSpecSteps`: `BK r s₀ out q rest` = `events out ++ (specRun r q rest).1 = (specRun r [] s₀).1` and equal blocked flags. `bk_init`, `bk_step` (non-blocking op: events appended, contents per `specOp`), `bk_block` (blocking op: `blockEvs` and flag `true`, matching `specRun`'s `none` branch, `Props/Phase7/Queue.lean:547-549`), `bk_end` (joined event, then the drained contents, flag `false`, matching `specRun r q []`, `:543`). Correct list facts; they state what the module doc says.
- `QueueFam2`: 33 chains and lemmas. The statements match the list in the note. `end_none_F`, `end_init_F`, `end_wait_F` are one-step chains with the callback list and the cell state as preconditions; `end_init_F` needs `cbs = [(hd + 1, .join j)]` (a handle `≥ 1`, consistent with the design's `1 ≤ handles`). `root_init_boundedConc_F` has `cap ≠ 0` (`ConcKeep`). `childNew_resume_F` and `rootWokenG_resume` are equalities of `resume`.
- `fsym_step`, `fsym_run n`: `n` is a step bound (`maxSteps`), not the exact count; each family before the last must meet `Tr`, which the tactic proves by unfolding and the kernel checks. `QueueFam2` (`import Lean`) and `FamFrame` are in `HeavyProofs` (`lakefile.lean`) and `heavyModules`; `QueueSpecSteps` is light and imported by `CatsEffectInLean.lean`.

### The argument for dropping `jp1_done`..`jp3_done`, `jp5_res`, `jp6_res`

- Root chains while the child is live (`RFr`): `j0_jp1_F` (precondition `c.outcome = none`, one step: `fsym_step`), `jpA_F` (`jp1` → `jp3`, `True`), `jp3_jp4_F` (`True`), `jp4_jp5_F` (`c.outcome = none`, bound 1: one step), `jp5_jp7_F` (`True`), `jp7_jp8_F` (`conts[ci] = cell0`). A precondition appears only on chains that start at `j0`, `jp4` or `jp7`, the three positions whose first step reads child data (`joinNext`, `joinReg`, `contGet`).
- `jp7_jp8_F` has the step bound 4. Can its precondition break after the first step? No: `TrR` says the root owns no heap field, so a family that stores the written cell (`conts.set ci cellWait`) cannot be an intermediate family; the cell write is in the last step, and the only read of the cell is the `contGet` at `jp7`. The note says `contGet` is one step; this agrees.
- Done-during-join: a child that ends while the root is at `jp1`..`jp3` has no callback (`end_none_F`); `jpA_F` and `jp3_jp4_F` need no precondition, and at `jp4` the root takes `jp4_done_F` (`PFr`). A child that ends while the root is at `jp5`, `jp6` (after the registration) writes `cellRes` (`end_init_F`); `jp5_jp7_F` needs no precondition, and at `jp7` the root takes `jp7_res_F`. So the Q3 paths `jp1_done`..`jp3_done`, `jp5_res`, `jp6_res` are not needed. The argument is correct. Review 29 N7 (first half: preconditions in the middle of a chain) is **closed** for the root.
- The Q4 chains `jpB_F` (`jp3` → `jp5`, precondition `c.outcome = none` over two steps) and `jpC_F` (`jp5` → `jp8`, `conts[ci] = cell0` over several steps) still exist in `QueueFam.lean` with multi-step preconditions. The coupling proof must use the Q5 cuts, not these (N4).
- Review 29 N7 (second half: the other fiber never writes cell `c`): the note's finding 5 (cells have an owner `fiber` field; only the child's `done` writes the root's cell `ci`; `cellC_ne_root`) gives the fact; the invariant that uses it is not written yet. Open until the `Spec` instance.

### Registry gap note

- Accurate: gap item (1) done (all remaining segments in frame form, listed); reusable parts of item (2) (`FamFrame`, `QueueSpecSteps`); not done: the child and root chain sets with next-position lemmas, the `run`/`idle` predicates, the `MultiFiber.Spec` instance. "Open." Last verdict stands.

## 5. Review 29 conditions and CI (state at 2026-12-15 20:46 UTC)

| Run | Workflow | Commit | State |
|---|---|---|---|
| `49600878328` | CI | `8cebcfa` | cancelled (superseded) |
| `49606616004` | CI | `7fce046` (contains `8cebcfa`) | **failure**: only "Difftest runner (Scala)": `FAIL: self-test time 60.2 s` (bound 60 s, `difftest/py/selftest.py:252`); Scala tests 1452/1452 passed; "Lean build and proof checks", inventory, forbidden escapes, wiki lint, every "Heavy module" and "Twin module" job, "Heavy proofs audit (roots, audit_heavy, axioms)" and "Twin checks aggregate": success |
| `49615862419` | CI | `8090c36` (contains `8cebcfa`; track Q5 only) | in progress: "Lean build and proof checks" success, "Difftest runner (Scala)" success; heavy and twin jobs partly running; "Heavy proofs audit" not started |
| `49642895715` | CI | `67b463b` | pending |
| `49555466426` | Paranoid (heavy), sharded | `71bcf4a` (branch `track-k2`) | in progress since 13:50 UTC |

- CI self-test times of the "Difftest runner (Scala)" job: 54.8 s (`3e54fb7`), 46.4 s (`213ec3e`), 42.6 s (`c10be6e`), 60.2 s (`7fce046`). The bound is near; the new `rThrow` part (`p_res_throw` 0.03) adds generator and Scala work (the track measured 47.6 s locally).
- **C1 (review 29) open**: the run on `7fce046` has every proof job green, including the aggregate "Heavy proofs audit" (it builds `QueueChild`, `QueueSegs`, `FamChain`, `FamSymRun`, `QueueFam`), but the Difftest job failed on the self-test time. Replaced by the new C1.
- **C2 (review 29) open**: no paranoid run on a commit with `8cebcfa`; the K2 sharded workflow is not merged. Replaced by the new C2.
- Review 29 notes: N1 done (`7fce046`). N2, N3, N5, N6: not addressed in this range (still low). N4: still valid (CE-0145 has one fiber; no new row depends on post-escape behaviour). N7: first half closed (section 4), second half open.

## 6. Gate judgment

**Batch 8.10: PASS on conditions C1, C2.** No blocker. Track N5 audited every user-code call site for a missing guard and found CE-0145: `allocatedCase` evaluates the user's `flatMap` function as a strict argument before its error handler exists, so `allocated`, `Resource#attempt` and `Hotswap#swap` leak the acquired resource when that function throws. The mirror, statement, refutation, fixed twin (PR #4630 shape, verified on `origin/series/3.7.x`), wrong functions, difftest (51,000 + 18,000 cases), bug record and reproducer meet sections 1–6 of `AGENTS.md`; the row is FAITHFUL. The three unfiled candidates have valid reasons. Track Q5 finished the frame forms of all harness segments and gave correct lemmas for the frame and the spec bookkeeping; its argument that the root's chain preconditions cannot break in the middle of a chain holds. No queue row changed status.

## Blockers

None.

## Conditions

- **C1** (batch 8.10 gate; replaces review 29 C1): CI green on `67b463b` (run `49642895715`) or on a later commit that contains it: "Lean build and proof checks" (`ResourceThrow`, `QueueSpecSteps`), "Difftest runner (Scala)" (the `rThrow` interpreter, `resthrow.jsonl`, and the self-test **within its 60 s bound**), "Heavy proofs audit" (now also `QueueFam2`, `FamFrame`), inventory and wiki checks. If the self-test fails on time again, record the log line and the measured time; do not change the 60 s bound (only the user can). A change that makes the self-test faster without removing coverage needs its own review.
- **C2** (replaces review 29 C2): one `paranoid.yml` run and one sharded `paranoid-heavy.yml` run (after the review of the track K2 workflow) on a commit that contains `67b463b`; record each kernel's result in `raw/`. A kernel that rejects a constant is a blocker. A coverage-check failure or a timeout: record it with the log line; fix the tool, not the check.

## Notes

- N1 (low; fixed by this review in the wiki): `wiki/cats-effect/resource-use-both-model.md`, section CE-0145, said the PR #4630 twin puts `continue(...)` "inside `F.defer`" and that PR #4630 "moved the call into `F.defer`". The real change is `(poll(F.unit) >> continue(head(b), tail, rel2))` (by-name `>>`), as `Model/ResourceFixed.lean` and the bug record say. It also cited `:503-511` for the site (correct: `RS:507-510`) and gave namespace 160 to `allocatedCaseFixed` (160 is the proof-only `AX` wrapper of the twin's `allocated`). Corrected.
- N2 (low): the audit's X3 class should also list `RS:509` (`rel(ExitCase.Canceled)` of a `makeCase` release, built after the acquire: a release function that throws for `Canceled` leaks the resource) and `Resource#mapK` (`RS:404-412`, eager `FunctionK` call before any acquire). Same decision (deterministic, not filed).
- N3 (low): the final generator (with `res_make_done`) has 18,000 agreeing cases; the 51,000-case run used the previous generator, whose changed part is a superset. Valid for the rule. If a later property depends on the `tpl_res_throw` distribution, run 50,000 cases with the final generator.
- N4 (low, for track Q6): `QueueFam.jpB_F` and `jpC_F` keep multi-step preconditions (`c.outcome = none` over `jp3` → `jp5`; `conts[ci] = cell0` over `jp5` → `jp8`). The coupling proof must use the Q5 cuts (`jp3_jp4_F`, `jp4_jp5_F`, `jp5_jp7_F`, `jp7_jp8_F`). Mark the two Q4 chains as superseded in their doc comment.
- N5 (info): the antecedents "pure acquire" and "emitting release" of `kernel.Resource.allocated.releaseOnError` restrict the input class to make the observation exact. Acceptable for a refutation. A proven companion (for example for the fixed twin) must state the general form (any acquire; the release counted by its own emissions or by a flag).
- N6 (medium, part of C1): the difftest self-test time is close to its 60 s bound on CI (42.6–60.2 s); track N5 adds one more appended template. Watch the time in the run on `67b463b`.
- N7: confidence 0.85. Facts come from reading code, diffs, remote refs and `gh` output, not from a build. CI on `67b463b` was pending and the run on `8090c36` in progress. Difftest agreement, the mutation check, reproducer outputs and the self-test time of the track are copied from the track notes, not verified.

## Metrics

- This batch: 1 row judged: 1 FAITHFUL (refuted: `kernel.Resource.allocated.releaseOnError`). 1 row with a note-only change keeps its last verdict.
- Phase 8 (reviews 21–30): 32 distinct rows judged: 32 FAITHFUL (4 proven, 12 refuted, 16 open), 0 HOLLOW.
- Registry (all phases): 125 entries; 7 proven, 24 refuted, 94 open (recounted).
- Inventory: 4 rows `todo` → `modelled` (`kernel.Resource.allocated`, `allocatedCase` (second entry), `make`, `flatMap`).
- Bug records: CE-0145 new (CE-0146..CE-0159 unused).
- Difftest (from the track note): 51,000 + 18,000 cases, 6 seeds, all agree; `rThrow` in 44,511 + 15,776 cases. Fixed cases `resthrow.jsonl`: 56 (28 replay agree; 28 TestControl unsupported in Lean).
