# Review batch 26 (2026-12-15): Phase 8 batch 8.6 gate (tracks N and Q) and Phase 8 gate

Reviewer: independent agent. It did not write the code. It read the diff `79177cd..221ce4d` (`Registry.lean`, `RegistryHeavy.lean`, `CatsEffectInLean.lean`, `lakefile.lean`, `inventory/inventory.csv`), `Props/Phase8/ParTraverseFinalizers.lean`, `Proofs/Phase8/ParTraverseFinalizers.lean`, `Proofs/Phase8/ParTraverseFinalizersFixed.lean`, `Model/ParTraverseFixed.lean`, `Model/ParTraverse.lean` (citations of `cancelAll`, `ifErr`, `ifCan`), `Props/Phase8/GuaranteeCaseBracket.lean`, `Proofs/Phase8/GuaranteeCaseBracketWitness.lean`, `Model/Bracket.lean:289-299`, `Model/Outcomes.lean:30-60, 120-140`, `tools/TwinSmoke/Main.lean` (diff), `Proofs/Phase8/MChain.lean`, `Proofs/Phase8/JoinRoot.lean`, `Proofs/Phase8/MSymRun.lean` (header, `queueProfile`, grep for escapes), `bugs/CE-0142.yaml`, `bugs/README.md`, `reproducers/CE-0142/Repro.scala`, `spikes/guaranteecase-bracket/Smoke.scala` (cancel part), the raw notes of tracks N, Q and Q continuation, the wiki changes, and the Scala source at `v3.7.1` (`~/Projects/cats-effect`, read only, HEAD `eb0cc258` not changed). It did not run a build, Lean, a test, sbt, scala-cli or a smoke tool. It ran only read-only commands: `gh run list`/`gh run view` on this repository; `gh pr view`/`gh pr diff 4736` and `gh search issues`/`gh search prs` on `typelevel/cats-effect`; `git log`/`git diff`/`git grep`/`git cat-file` (also `git diff v3.7.1 de84c01f76|afba151302 -- GenConcurrent.scala` in the Cats Effect checkout: empty); `python3 scripts/check_wiki.py`; `python3 scripts/check_forbidden.py`.
Reviewed commit: `221ce4d` (`origin/main`). Range: `79177cd..221ce4d` (review 25 `3002253`, `50609c5`; start `e9aae65`; track Q `d9ff6ea`; track N `d746835`, merge `de268fe`; track Q continuation `c07fd75`, merge `221ce4d`).
Rubric: `AGENTS.md` sections 5 and 6 (MIRROR, PROPERTY, SETTLED, wrong-function test; when unsure, the answer is no); decisions 27, 45, 53, 58; review batch 25 (conditions C1–C3, notes N2, N3).
Abbreviations: `GC` = `kernel/shared/src/main/scala/cats/effect/kernel/GenConcurrent.scala`, `IOS` = `core/shared/src/main/scala/cats/effect/IO.scala`, `SUITE` = `tests/shared/src/test/scala/cats/effect/IOSuite.scala`, `P8` = `CatsEffectInLean/Proofs/Phase8/`.

## Summary

| # | Entry | Status | MIRROR | PROPERTY | SETTLED | Wrong function | Verdict |
|---|---|---|---|---|---|---|---|
| 1 | `core.IO.parTraverseN.workersFinished` (new) | refuted (CE-0142) | yes | yes (twin + intent; N1) | yes (kernel; bug record; reproducer) | fixed twin meets it on the witness and in 34,450 random runs | FAITHFUL |
| 2 | `core.IO.guaranteeCase.unitBracketCase` (new) | open | yes (one citation slip, N3) | yes (`UserFnOK` is a type invariant; no outside cancel, N4) | open | input-level only (`wrongRel_differs`, twinsmoke, real library; N5) | FAITHFUL (statement) |
| 3 | `std.Queue.Concurrent.seqSpec`, `std.Queue.Async.seqSpec`, `std.Queue.twinSeq` (note) | open | unchanged | unchanged | open | unchanged | last verdict stands (note accuracy, N6) |
| 4 | `std.Dequeue.seqSpec`, `std.PQueue.seqSpec` (note) | open | unchanged | unchanged | open | unchanged | last verdict stands |

"Unchanged": `prop`, `rows`, `status`, `thm` of rows 3–4 did not change (`git diff --word-diff 79177cd..221ce4d`: only `note` text).

This batch: 2 new rows judged, 2 FAITHFUL (1 refuted, 1 open). 5 rows with note-only changes keep their last verdict. No row is HOLLOW.
Audit (recounted from both registries, `status :=`): 118 entries, 7 proven, 20 refuted, 91 open (`Registry.lean` 104: 2/16/86; `RegistryHeavy.lean` 14: 5/4/5). One new bug record: CE-0142 (known upstream as open PR #4736).
Blockers: none. Gate batch 8.6: **PASS on condition C1**. Phase 8 gate: **PASS on conditions C1, C2, C3** (section 6).

---

## 1. Track N: `core.IO.parTraverseN.workersFinished` and CE-0142

### MIRROR

- The statement uses `parTraverseNIO` of `Model/ParTraverse.lean`, the Phase 6 mirror of `GC:145-249` (reviewed FAITHFUL in reviews 7 and 12; the file did not change in this range). The relevant parts are mirrored in the source order: `cancelAll` (`GC:154-164`) = `refGet` then `parTraverse_` of `result.complete(causeOC).ifM(fiber.cancel, unit)` (`Model/ParTraverse.lean:149-151, 333-354`); the `Errored` branch `ifM(result.complete(oc) <* cancelAll(Some(e)), false.pure)` (`:109`, `:520`); the `Canceled` branch with `.start` (`:111`, `:529`); `k3` = `results.flatMap(_.sequence).onCancel(cancelAllAndJoin)` (`GC:245`).
- Harness (namespace 150): `f(a) = (emit Start(a) *> cede^k *> base).onCancel(emit Fin(a))`. `Start`, `Done`, `Fin` are data in `Heap.out`. A worker that emitted `Start(a)` is inside its `onCancel` region, so "finished" = `Done(a)` or `Fin(a)`. Correct: the `onCancel` finalizer runs only on cancel, and `Done` is emitted inside the base thunk before it returns or throws.
- Answer: **yes**.

### PROPERTY

- Claim: when the root completes (any outcome), `count Start(a) ≤ count Done(a) + count Fin(a)` for every input. Quantified over all `HashSet` orders (`ord` with the `Perm` constraint), all `n ≥ 1` (`require`, `GC:146`), all inputs, all behaviour tables, all fuel and `PChoice` lists. No hypothesis on `f`. `fatal` halts are not `done`, so they are excluded correctly.
- Sources. Not a Scaladoc sentence: the Scaladoc of `parTraverseN` (`GC:133-144`) does not say that the other tasks finish first. The sources are (a) the twin `parTraverseN_` (`GC:308-316`: `awaitAll` cancels and `cancel` backpressures; `GC:327-331` `work.guaranteeCase` cancels all on error), the twin `parTraverse` (via `both`), the cancel path of `parTraverseN` itself (`GC:166-168`, `:245`); (b) the intent of commit `a127f71f5b` (`GC:198`: "we can't fire-and-forget this one because final results don't block on cancelation"); (c) `SUITE:1671-1715`: the test accepts `Vector("started", "canceled", "outcome")` only, so the maintainers expect a canceled worker's finalizer before the outcome. I read the test: it encodes this order for a late-started worker (the double-check path `GC:218-220`, where `fiber.cancel` is waited for). So the promise is consistent across the library, and the error path is the only exception.
- One counter-reading (N1): the Scaladoc says "Any errors or self-cancelation will immediately abort the sequence". "Immediately" could be read as "do not wait". But `parTraverseN_` has the same sentence and waits, and the self-cancel case ("immediately" too) waits. So the reading does not hold. The bug record should still name it in `maybe_intended`.
- Answer: **yes**.

### SETTLED

- `parTraverseNWorkersFinished_refuted` (`P8/ParTraverseFinalizers.lean`): `breaks` turns one run with `violB = true` into `¬ parTraverseNWorkersFinished`; the proof is sound by reading (`runObsP` gives `some o`, `o ∈ outcomesP` with witness `⟨fuel, cs, hr⟩`, the summary is `done`, `omega` on the counts). The run: `n = 2`, inputs `[1, 2]`, `f(1) = never`, `f(2) = cede *> raise E3`, identity order, `cs = []`, fuel 150, `decide +kernel`. No forbidden tactic (`check_forbidden.py` exit 0). The theorem type is exactly `¬` of the registered `prop`.
- The witness is ordinary: one failing task, one long task with a finalizer.
- Bug record and reproducer: see below. Answer: **yes**.

### Wrong-function test (for a refutation)

- The test for a refuted row asks whether a correct function also breaks the statement (then the statement is false for every implementation). No: `fixed_meets` (kernel) shows that the fixed twin completes `Errored(E3)` with `Fin(1)` in the output and `violB = false` on the same input and schedule; `fixed_meets_cancel` shows the same on the self-cancel path. `ptfinsmoke` (two runs of 20,000, 34,450 completed): v3.7.1 668 + 677 = 1,345 violations, fixed twin 0. So the statement separates the two functions.

Verdict entry 1: **FAITHFUL**.

### The fixed twin (`Model/ParTraverseFixed.lean`)

- It changes two closures through an environment wrapper (`fixedEnv`); the rest of the mirror is shared. `k3`: `.onCancel(.handleErrorWith(traverse.flatMap(sequence), e => joinAll *> raise e), cancelAllAndJoin)`. `ifCan`: `result.complete(Canceled) <* cancelAll(None)` (no `.start`).
- Compared with PR #4736 (`gh pr diff 4736`, read): the PR replaces `.onCancel(cancelAllAndJoin)` by `.guaranteeCase { Errored => joinAll; Canceled => cancelAllAndJoin; Succeeded => unit }`, drops `.start` in the `Canceled` branch, and changes `ifM(…, false.pure)` to `ifM(…, F.unit)` with `*>` for `<*` (no change in behaviour, the result is voided). Differences of the twin: (1) `joinAll` runs in a finalizer in the PR, so it is masked; in the twin it is cancelable. This matters only for an outside cancel during `joinAll`, and the statement has none. (2) The step counts differ (auto-yield position); not observed by this statement. The module doc says both. **A faithful fix for this statement**, correctly called an approximation.
- Location: the twin and `ParTraverseFinalizersFixed` are in the default target, not in `TwinChecks`. Decision 45 puts fixed-twin checks that take several minutes in `TwinChecks`; these take 13 s and 1.3 GB, so the default target is allowed. Precedent (`PollInFinalizerFixed`, `RacePairReportFixed`) is `TwinChecks`. Not a defect; for consistency, move them to `TwinChecks` when the module grows (N2).

### Bug record CE-0142

| Field | Check |
|---|---|
| `id`, `title`, `kind`, `area`, `files`, `functions` | correct; citations checked at v3.7.1 (`GC:154-164`, `:192-203`, `:228-237`, `:245`, `:308-316`; `IOS:1593-1594`) |
| `summary`, `cause` | correct and agree with the kernel witness and with PR #4736's description |
| `duplicates` | **duplicate of open upstream PR #4736** ("Fix parTraverseN race", 2026-12-05, open, not merged; checked with `gh pr view`). `bugs/README.md:35` says a known defect still gets an id; the record names the PR under `upstream`. My queries: `gh search issues "parTraverseN finalizers"` (0), `gh search prs "parTraverseN" --state open` (#4736, #4700 unrelated, #4468 unrelated). So CE-0142 is a confirmation of a known defect, **not a new finding**. Count it as "known upstream" in headline numbers (N1). |
| `priority` medium, `likelihood` medium | honest: ordinary use (`Resource` in tasks), the effect is a finalizer that outlives the call, no hang, no lost error |
| `maybe_intended` "Unlikely" | honest: commit `a127f71f5b`, `SUITE:1671-1715`, `SUITE:1825-1892`, `SUITE:2158-2175`, PR #4736. Add the "immediately abort" reading (N1). |
| `reproducer` | `TestControl.executeEmbed`, deterministic; scenarios A (`parTraverseN_`), B (`parTraverseN`), C (self-cancel); prints `REPRODUCED CE-0142` only for `A && !B && C`. Control A and C protect against a wrong test. Good. |
| `output` | v3.7.1, `series/3.x` (snapshot `de84c01f76`), `series/3.7.x`. I confirmed that `GC` is the same at `v3.7.1`, `de84c01f76` and the current `series/3.x` head `afba151302` (`git diff`: empty). I did not run it. |
| `lean` | property and theorem names match the registry |

The status comment says "upstream fix open (PR #4736)". Good enough; "known upstream" would match `CE-0001`–`CE-0003`.

## 2. Track N: `core.IO.guaranteeCase.unitBracketCase` (open)

### MIRROR

- Left side `guaranteeCaseIO (.ext s) k` (`IOS:523-530`); right side `bracketCaseIO (.ext u) use rel` = `bracketFullIO (constThis u) use rel` (`IOS:370-371`, `IOS:1826-1830`). Both are Phase 6 mirrors (`Model/Bracket.lean:292-299`, reviewed in reviews 4 and 6). No hand-written specification.
- Citation slip (N3): the registry note says "IO.bracketFull IO.scala:2023-2064". `IO.bracketFull` is at `IOS:1826-1830`; `IOS:2062-2064` is the `asyncForIO` override that calls it. The module doc has the correct `:1826-1830`.
- Answer: **yes**.

### PROPERTY

- Source (c): `IOS:516-518`, "This equivalence always holds". Conclusion `IOEqv` = `EqvP` (exact outcome sets: result, `out`, `refs`, reports; all schedules with preemption).
- Hypotheses: `LibEnv`; `ioOf u = pure unit` (that is `IO.unit`); `constProg env use (ioOf s)` (`use = _ => io`) and `RelIsSnd env rel k` (`rel = (_, e) => f(e)`): these define the right side of the Scaladoc, not restrictions. `WellFormed` of `io` and of the left side (decision 27, a type invariant). `UserFnOK use`, `UserFnOK rel`.
- Is `UserFnOK` a documented precondition or does it assume away the interesting case? It says: the id is even (a user closure, not a library closure) and its captured handles are ones that code with no handle can name (`WF.capOK lib (fun _ => false)`). Both are facts about Scala lambdas written by the user: they cannot capture a library-private value. It says nothing about behaviour. `f = k` stays free: it may emit, raise (the twinsmoke `f` throws on `Canceled` with probability 1/5), return any program, suspend (`never`, `async` inside the returned program), depend on the outcome. `io` is any well-formed program (it may raise, self-cancel, start fibers). So `UserFnOK` is a type invariant, **not** an assumption that removes the interesting case. It replaced a `WellFormed` of the right side that was never true (vacuous): the witness found it. The new form is correct and stronger.
- Limit (N4): `EqvP` has no outside cancel (`Model/Outcomes.lean:30-50`, a project-wide decision for law statements; reason: auto-yield positions). The two sides differ mainly in their mask structure (one `uncancelable` region vs `uncancelable` around `acquire` plus a second `guaranteeCase`), and that difference is visible only with an outside cancel. So the statement covers self-cancel, errors and finalizer errors, but not the cancel race. The real-library spike covers it (outside cancel at 0–3 s in `TestControl`, 21,500 equal pairs). This is a known model scope, not a hidden hypothesis. A second statement over `EqvExt` would close it.
- Answer: **yes** (with N4).

### SETTLED

- Open with a note ("needs a simulation proof over Step/SchedP"). Allowed.
- Satisfiable (decision 53): `guaranteeCaseIsUnitBracketCase_satisfiable` meets all eight hypotheses on one input and gives both exact sets `{Errored(E2), out [3]}` by kernel. Read: sound.

### Wrong-function test

- `wrongRel_differs`: `rel = _ => IO.unit` gives `{Errored(E2), out []}`. twinsmoke: `rel = (_, _) => f(Canceled)` differs in 17 of 30; real library: 86 of 150 and 1,152 of 2,000. These are wrong inputs (`RelIsSnd` fails), not a wrong library function. But a broken `bracketCase` that drops or mis-passes the outcome to `release` gives the same observations as these inputs, so the conclusion would catch it. An "always error" or "never run finalizers" `guaranteeCase` also differs from the right side on the witness. So the statement is not hollow. For a cleaner record, add one library-side wrong function (N5).
- Model smoke: `twinsmoke 300 0 3 guaranteeCaseIsUnitBracketCase`: 284 equal, 0 different, 16 inconclusive, 0 hypothesis failures. Small (300 samples, depth 3), acceptable for an open row.

Verdict entry 2: **FAITHFUL** (statement, open).

## 3. Track N: candidates set aside

- **N2 deferred** (`parTraverseN_(f)` ≡ `parTraverseN(f).void`): correct; `parTraverseN_` is not mirrored, so a statement needs a mirror and a 50k difftest first (`AGENTS.md`, step 2).
- **N3 deliberate** (`IO#guaranteeCase` reports a finalizer error in the error case, the kernel default drops it): `MonadCancel.scala:365-372` uses `handleError(fin(…))(_ => ())`; `IOS:523-530` uses `reportError`. Commits `40a7dde791` ("Add reportError helper and use it for onError") and `4764d05e48` ("Use reportError when applicable") are in the history (`git log -1`). The difference is in reports only, not in outcomes. `semantics.md` now records it. Agreed: deliberate.
- **N5 deliberate** (a task can start after an error): `SUITE:1671-1715` accepts `Vector("outcome")` or `Vector("started", "canceled", "outcome")`, so a worker that starts after the error and is then canceled is accepted. Agreed. Note: the same test also requires `canceled` before `outcome`, which supports CE-0142 (section 1).
- **N6 not registered** (`Resource.both` exit cases): 6 real-library probes match the doc; no statement. Acceptable as a search record; it is not a row.
- `semantics.md` lines for N3 and N5 are correct.

## 4. Track Q: root side of the Queue harness join, child probe, `twinSeq`

### Theorem statements (`P8/JoinRoot.lean`)

- `j0_to_j8 o rt g c h : MChain … (j0 o rt g c h) (j8 o rt g c h)`. Free: object id `o`, resume tag `rt`, idle entry `g`, child entry `c` (as `{ c with outcome := none }`), heap `h`. The end state: root `rootWait` (finalizers `monitorDeregister s`, `contGetFin s`, `joinClear 1 h.handles`, `suspended := true`), heap `heapWait h` (one new cont cell `waiting`, `handles + 1`), child `childReg c h` (callback `(h.handles, join s)` added in front; other fields of `c` kept). This holds for any value of the free variables, because `MChain` is proven by `msym_run` with these variables free, and the kernel checks the term.
- "Any frame" is true for `rt`, `g`, `c` (except its outcome), `h`, `o`. It is not true for the root entry itself: `rootF` fixes `conts := [runTerminusK]`, no finalizers, empty object stack, empty mask; and the fiber table is exactly `[g, c]`. That is the harness shape (`joinNext` is at top level of the root program, one child), so the claim is correct for its use. I made the wiki text exact (section 5).
- `rootWoken_resume`: one equation for `resume` of the woken root (`asyncContinueSuccessfulR`, `.val a` on the object stack). `h` (indices in the finalizers) and `H` (the heap at resume) are separate free variables, so the equation is more general than needed. The result counters `512, 1024, false` are fixed values of `resume`. Correct.
- `j0_done`, `jn_to_cn`: the child is `{ c with outcome := some oc }`. `fiber_with_outcome` proves `c.outcome = some oc → c = { c with outcome := some oc }` (`cases c; simp_all`), so every child with outcome `oc` is covered. The claim "general via `fiber_with_outcome`" is correct.
- Not proven: the coupling between `j8` and `rootWoken` (the child's completion invokes the callback and sets the cell), the child side, the `Spec` instance. The notes say this.

### Tools

- `MChain` (reflexive-transitive closure of `MStep`, `trans`, `OnChain`, `onChain_next`): sound by reading.
- `msym_run`, `msym_eq` (`MSymRun.lean`, `import Lean`, heavy): meta code that builds terms; the kernel checks them. No `addDecl`, axiom, `ofReduceBool`, `native_decide`, `partial`, `unsafe` (grep). `queueProfile.simpExtra = [Codec.unlistV_listV]`, a proven theorem (`Model/Codec.lean:385`). Sound.
- The three modules are heavy (lakefile roots and `heavyModules`, both +3). CI heavy jobs on `221ce4d` must check them (C1).

### Child probe and the free-capacity blocker

- The probe (child `offer` on `boundedConc 1`, 9 `MStep`s, free frame) is in scratch files, **not committed**. So it is not evidence that CI or a reviewer can check. The registry notes of `std.Queue.Concurrent.seqSpec` and `std.Queue.twinSeq` state it as a fact; the raw note says "scratch files, not committed". I marked the wiki text (section 5). The registry note should say so too (N6).
- The blocker analysis (a free `cap` makes `Obj.ofId?`/`famOf` irreducible; an abstract decoder with an equality proof is needed, as `decM`/`decB`) is plausible by reading `MSymRun.lean` and the object id form. I did not verify the 33 GB figure.
- Scope decision (no `Spec` instance for cap 1 only): agreed. A single `k` and `s` is cheaper with `outcomesP_iff_of_cert`, and a cap-1 `Spec` would not settle any registered row (the rows quantify over all capacities).

### `twinSeq` candidate status (review 25 N2)

- Still a candidate note, no bug record. The ~48 GB heap estimate (2^31 list cells without compressed pointers, which the JVM turns off above 32 GB of heap) is consistent with review 25 (32–64 GB). The 20 GB process rule blocks a reproducer. So "no bug record" is the correct state under `AGENTS.md` section 4 (a refutation needs a reproducer). Review 25 N2 (refute the pair when the progress lemma exists, add a `< intMax` variant) stays open.

## 5. Wiki text corrected by me

- `phase8-proofs.md`, track Q: the root entry is fixed (`rootF`) and the fiber table is `[g, c]`; the child probe is scratch-only and not checked by CI.
- `agent-workflow.md`: review log line for batch 26.

## 6. Phase 8 gate: review 25 C1–C3 (state at 2026-12-15 04:45 UTC)

| Run | Workflow | Commit | State |
|---|---|---|---|
| `49454750378` | CI | `79177cd` | in progress: 198 of 199 jobs success (Lean build, every heavy module, twin jobs, `twin-checks`); "Heavy proofs audit" in progress |
| `49456400622`, `49462165587`, `49464372689` | CI | `e9aae65`, `d9ff6ea`, `de268fe` | cancelled (superseded by pushes) |
| `49465224491` | CI | `221ce4d` | pending |
| `49405971454` | Paranoid (heavy) | `55fc368` | export success; kernel default success (00:58–03:11), nanoda success (00:58–01:48), lean4lean success (00:58–03:35), lean-paranoid success (00:58–04:28); con-ron, con-leche in progress |
| `49453184339` | Paranoid (default) | `8e5ffce` | **success** ("Independent kernels", step `lake check --paranoid`, 03:13–03:35) |
| `49453187738` | Paranoid (heavy) | `8e5ffce` | "Heavy proofs export" in progress |

- Review 25 C1: pending (heavy audit). A green run on `221ce4d` also closes it (`221ce4d` contains `79177cd` and builds every module of it).
- Review 25 C2: (a) 4 of 6 kernels success, 2 in progress; (c) **closed**: run `49453184339` succeeded; this review records it in `raw/` (notes file); (d) pending.
- Review 25 C3: pending. No `paranoid-heavy.yml` run on a commit that contains `79177cd` yet.
- New constants since `79177cd` that no six-kernel run has seen: default target (`ParTraverseFinalizers`, `ParTraverseFixed`, `ParTraverseFinalizersFixed`, `GuaranteeCaseBracket*`) and heavy (`MChain`, `MSymRun`, `JoinRoot`). So C3 now names `221ce4d` and both paranoid workflows. The weekly runs (`paranoid-heavy.yml` Sunday 2026-12-20 03:41 UTC, `paranoid.yml` Monday 2026-12-21 03:17 UTC) run on `main` and are enough.
- `git diff --stat 79177cd..221ce4d -- .github scripts tools/ModuleAxioms.lean tools/HeavyDecls.lean` is empty: no gate file changed in this range.

## 7. Process findings

- P1 (track N): `pkill -f "ptfinsmoke 20000 0"` killed the agent's own shell (exit 144). Process rule breach (kill only known PIDs). No effect on results; the track recorded it and the rule (`phase8-search.md`).
- P2 (track Q continuation): one Lean process reached 33 GB resident in 6 min before it was stopped (exit 143), above the 20 GB per-process rule. Self-reported; no other process affected. For symbolic runs with new free variables, start them under a hard memory limit (for example `systemd-run --user -p MemoryMax=20G` or `ulimit -v`), so the rule is enforced and not only observed.

## 8. Metrics

- This batch: 2 new rows judged: 2 FAITHFUL (1 refuted: `core.IO.parTraverseN.workersFinished`; 1 open: `core.IO.guaranteeCase.unitBracketCase`). 5 queue-family rows with note-only changes keep their last verdict.
- Phase 8 (reviews 21–26): 25 distinct rows judged, 25 FAITHFUL (4 proven, 8 refuted, 13 open), 0 HOLLOW.
- Registry (all phases): 118 entries; 7 proven, 20 refuted, 91 open (recounted).
- Bug records: CE-0142 new (known upstream: open PR #4736). No new unreported defect in this batch.
- Difftest: no new difftest run. Smoke: `ptfinsmoke` (34,450 completed runs), `twinsmoke` family `guaranteeCaseIsUnitBracketCase` (300 samples), real-library spikes (21,500 pairs; 6 `Resource.both` probes).

## 9. Gate judgment

**Batch 8.6: PASS on condition C1.** No blocker. CE-0142 is a correct refutation with a correct, deterministic reproducer and an honest record; it is a duplicate of open upstream PR #4736. The `guaranteeCase` statement is faithful; `UserFnOK` is a type invariant, and its replacement of a vacuous hypothesis is an improvement. Track Q's root-side theorems hold as stated for the harness shape; no row changed status.

**Phase 8 gate: PASS on conditions C1, C2, C3.** The orchestrator confirms them; no new review is needed for that. A kernel that rejects a constant is a blocker and needs a review. Phase 9 needs a separate user decision (`AGENTS.md`).

## Blockers

None.

## Conditions

- **C1** (batch 8.6 gate and Phase 8 gate; replaces review 25 C1): CI green on `221ce4d` (run `49465224491`) or on a later docs-only commit that contains it. It must include "Lean build and proof checks" (default target with `ParTraverseFinalizers`, `ParTraverseFinalizersFixed`, `GuaranteeCaseBracketWitness`), "Heavy module" jobs for `MChain`, `MSymRun`, `JoinRoot`, and "Heavy proofs audit". A green `49454750378` on `79177cd` alone closes review 25 C1, not this C1. If a job fails for memory or time, report it; do not change a gate.
- **C2** (Phase 8 gate; review 25 C2 (a), (d); (c) closed here): (a) run `49405971454` completes; record con-ron and con-leche in `raw/`. (d) `paranoid-heavy.yml` run `49453187738` completes; record each kernel's result. A kernel that rejects a constant is a blocker. A timeout or resource failure: record it with the job log line, and do not change a gate; if a fix needs a user-only change, write it to `QUESTIONS.md` and keep C2 open.
- **C3** (Phase 8 gate; replaces review 25 C3): one `paranoid-heavy.yml` run and one `paranoid.yml` run on a commit that contains `221ce4d` (the weekly runs of 2026-12-20 and 2026-12-21 are enough), so that `MultiFiber`, variant 13, `MChain`, `MSymRun`, `JoinRoot` and the CE-0142 and `guaranteeCase` modules meet all six kernels; record them as in C2.

## Notes

- N1 (low): CE-0142 is known upstream (open PR #4736). Count it as "known upstream" in headline numbers, as `CE-0001`–`CE-0003`. Add to `maybe_intended`: the Scaladoc "will immediately abort the sequence" (`GC:137`; the same sentence for `parTraverseN_` at `GC:256`) could be read as "do not wait", but `parTraverseN_` has the same sentence and waits, and so does the self-cancel path.
- N2 (low): `Model/ParTraverseFixed.lean` and `ParTraverseFinalizersFixed.lean` are in the default target; earlier fixed twins are in `TwinChecks`. Allowed by decision 45 (13 s); move them if they grow.
- N3 (low): `core.IO.guaranteeCase.unitBracketCase` note cites "IO.bracketFull IO.scala:2023-2064"; correct is `IO.scala:1826-1830` (the companion `bracketFull`; `:2062-2064` is the instance override).
- N4 (medium for this row): `EqvP` has no outside cancel, and the two sides differ mainly in masks. State a second form over `EqvExt` (outside cancels at task boundaries) when the simulation proof starts; the real-library spike with outside cancel (21,500 pairs) supports it.
- N5 (low): the wrong-function evidence of `guaranteeCase` is input-level (`rel` breaks `RelIsSnd`). Add one library-side wrong function (for example a `bracketFull` variant that passes `Succeeded` to `release` always) to twinsmoke or a kernel check.
- N6 (low): the registry notes of `std.Queue.Concurrent.seqSpec` and `std.Queue.twinSeq` state the child probe (9 `MStep`s on `boundedConc 1`) as a result; it is a scratch experiment, not in the repository. Say "scratch, not committed", or commit it as a heavy module.
- N7 (from review 25 N2, N3): `twinSeq` unbounded pair and the "every script has an observation" corollary are unchanged.
- N8: confidence 0.85. Facts come from reading code, diffs and `gh` output, not from a build. CI on `221ce4d` was pending. Smoke counts, memory figures, the reproducer output and the scratch probe are copied from the track notes, not verified.
