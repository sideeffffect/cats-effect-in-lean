# Review batch 31 (2026-12-16): Phase 8 batch 8.11 gate (tracks Q6 and N6)

Reviewer: independent agent. It did not write the code. It read the diff `631a34f..8d93d3d` (`Registry.lean`, `RegistryHeavy.lean`, `lakefile.lean`, `CatsEffectInLean.lean`, `inventory/inventory.csv`, `.github/workflows/ci.yml`, `bugs/CE-0146.yaml`, `reproducers/CE-0146/Repro.scala`, `difftest/py/gen.py`, `typecheck.py`, `opcount.py`, the Scala `Ast`/`Interp`), `Model/ResourceGuarantee.lean`, `Props/Phase8/ResourceGuaranteeCase.lean`, `Proofs/Phase8/ResourceGuaranteeCase.lean`, `Model/Resource.lean` (`applyRel`, `cloCall`), `Model/ResourceUse.lean` (`applyRelX`, `libRelApp`, `UEnv.rx`), `Proofs/Phase8/QueueFam3.lean`, `QueueConcCore.lean` (`ChildI`, `BlkX`, `CNorm`, `CL`, `RB`, `RC`, `Idle`, `Run`, `QQ`, `outcomes_of_child`), `QueueConcChild.lean` (`NBD`, `BlkD`, `BlkW`, `Disp`, `CSeg`, `CP`), `QueueConcSpec.lean`, the `QueueFam.lean` doc change, `Props/Phase7/Queue.lean` (`ConcAny`, `ruleOf`, `SeqSpec`), the raw notes of tracks Q6 and N6, `spikes/queue-conc-seq/README.md`, the wiki changes, and the Scala source at `v3.7.1` (`~/Projects/cats-effect`, read only, HEAD `eb0cc258` not changed). It did not run a build, Lean, a test, sbt, scala-cli or the difftest. Read-only commands only: `git log`/`git diff`/`git show`/`git merge-base` (also `git show origin/series/3.x:...` and `origin/series/3.7.x:...` in the Cats Effect checkout, without a checkout); `gh run list`/`gh run view` on this repository; `gh search issues`/`gh search prs`/`gh issue view` on `typelevel/cats-effect`.
Reviewed commit: `8d93d3d`. Range: `631a34f..8d93d3d` (track Q6 `62505cc`, `3f202e0`, `673b713`, `7d14c7c`, `9e9feed`, merge `176930a`; track N6 `38606e6`; merge `8d93d3d`).
Rubric: `AGENTS.md` sections 5 and 6 (MIRROR, PROPERTY, SETTLED, wrong-function test; when unsure, the answer is no); decisions 27, 53, 58; review batch 30 (conditions C1–C2, notes N1–N7).
Abbreviations: `RS` = `kernel/shared/src/main/scala/cats/effect/kernel/Resource.scala`, `MC` = `kernel/shared/src/main/scala/cats/effect/kernel/MonadCancel.scala`, `IOS` = `core/shared/src/main/scala/cats/effect/IO.scala`, `GS` = `kernel/shared/src/main/scala/cats/effect/kernel/GenSpawn.scala`, `P8` = `CatsEffectInLean/Proofs/Phase8/`.

## Summary

| # | Entry | Status | MIRROR | PROPERTY | SETTLED | Wrong function | Verdict |
|---|---|---|---|---|---|---|---|
| 1 | `std.Queue.Concurrent.seqSpec` (status change) | proven | yes (harness and op chains unchanged; new proof uses the real chains and decoders) | yes (statement unchanged; `ConcAny` = documented capacity preconditions) | yes (type exact; CI built it, axioms checked) | statement unchanged: battery `QueueBatteryConc`, `QueueBatterySync` still break it | **FAITHFUL** |
| 2 | `kernel.Resource.guaranteeCase.releaseOnFinError` (new) | refuted (CE-0146) | yes | yes (pure acquire, emitting release, `fin(Canceled)` = `Resource.unit`: witness-class restrictions, as review 30) | yes | fixed twin meets both cases; always error, always cancel, never call `fin`: rejected (kernel); never release: the v3.7.1 refutation | **FAITHFUL** |

This batch: 2 rows judged: 2 FAITHFUL (1 proven, 1 refuted). Four inventory rows moved `todo` → `modelled` (section 2, MIRROR): all four are covered.
Audit (recounted from both registries, `status :=`): 126 entries, 8 proven, 25 refuted, 93 open (`Registry.lean` 111: 2/21/88; `RegistryHeavy.lean` 15: 6/4/5). Matches the expected count. The Q6 row moved from `Registry.lean` to `RegistryHeavy.lean`. New bug record: CE-0146.
Blockers: none. Gate batch 8.11: **PASS on conditions C1, C2** (section 6).

---

## 1. Track Q6: `std.Queue.Concurrent.seqSpec` (proven)

### MIRROR

- The statement and the harness did not change: `git diff 631a34f..8d93d3d -- CatsEffectInLean/Props/` shows only the new N6 file. `concSeqSpec = SeqSpec ConcAny` runs `rootIO k [s] [] (.join [0])` (mirror of the `QueueSuite` harness, judged in earlier batches).
- The proof uses the real model. The root start chains `root_init_*_A0` (`QueueFam3`) are symbolic runs (`fsym_run_q 4`) of `QueueSegs.rootStart` over `rootIO k …` for each kind. The child chains in `dispA`/`dispS` are the `QueueFam`/`QueueFam2` chains (`offer_room_F`, `offer_full_dropping_F`, `offer_full_circular_F`, `tryOffer_*_F`, `take_some_F`, `tryTake_*_F`, `size_F`, `takeA_F`..`takeC_F`, `offerA_F`..`offerC_F`, `s_*_F`, `sOfferA_F`..`sTakeC_F`, `dr_some_D`, `dr_none_D`, `s_dr_none_D`). Their object id is `o` with `DecQ o qk cap 0` / `DecS o 0`. In `concSeqSpec_proven` the hypotheses are `decQ_objId .bounded cap 0`, `decQ_objId .bounded intMax 0`, `decQ_objId .dropping cap 0`, `decQ_objId .circular cap 0` and `decS_syncObjId 0`, the real decoder equations (track flag (a)). The same `o` unifies with the root chain's `jStart (QueueConcurrent.objId …)`.
- `outcomes_of_child` is generic in `ChildI`, but a wrong `ChildI` cannot be built. `ChildI.cls` asks each child position for a real `MStep {} cmm qenv` (the real scheduler step in the real environment `qenv`), or a real `MStep` to a suspended state (`BlkX`), or a cede with a real `resume`. `ChildI.init` must hold at the real child start state `cBV o (sv []) (s₀.map Op.toVal)`. The two end cases carry `events … = (specRun r [] s₀).1`. So `ChildI` is evidence for the real runs, not a hand-written specification.
- Blocked state (track flag (b)). `BlkX s X` lists: `X.2 = .endFiber`, outcome `none`, fiber id `1`, table, callbacks, `ready`, `broken`, `timers` kept, handles not smaller, `RootKeep` (the root's cells kept), events = spec, spec flag = `true`. `BlkD.dF` proves the first ten facts for the real `D` states by `rfl` and `rootKeep_set` (the only `conts` change is `set c waiting` on the child's own cell `cellC`, `fiber = 1`). The list leaves out the child's own cell, refs and its table entry. That is a weaker invariant, which is sound: after `Run.cblk`, the child is `CL.blocked` (not in the ready list, `RLb … false`), and the remaining root steps (join wait) do not need those facts. The field list matches the real suspended state where it says something.
- `ruleK` agrees with `ruleOf` on all `ConcAny` kinds (`boundedConc cap` → `.block cap`, `unboundedConc` → `.block intMax`, `droppingConc cap` → `.drop cap`, `circular cap` → `.circular cap`, `synchronous` → `.sync`); `QQ` is the conclusion of `SeqSpec` word for word.
- Inventory: the row's `rows` list did not change; all were `modelled` before. Answer: **yes**.

### PROPERTY

- Unchanged and judged FAITHFUL as a statement in earlier batches. Hypothesis `ConcAny k` (track flag (c)): `boundedConc` with `1 ≤ cap` (`ConcKeep`), `droppingConc`/`circular` with `1 ≤ cap`, `unboundedConc`, `synchronous`. These are the documented capacity preconditions: `Queue.bounded(0)` returns a synchronous queue (`std/.../Queue.scala:74-91`), `circularBuffer` and `dropping` assert a positive capacity (`assertPositive`). Review 28 N5 is respected: the cap-0 bounded path is outside the row because it is not reachable as `boundedForConcurrent(0)` from the public API. No other hypothesis. Answer: **yes**.

### SETTLED

- `concSeqSpec_proven : CatsEffectInLean.Props.Phase7.Queue.concSeqSpec`: the theorem type is exactly the registered `prop` (`RegistryHeavy.lean:273-275`). Case split on `ConcAny` covers all five kinds.
- No forbidden construct in `QueueFam3`, `QueueConcCore`, `QueueConcChild`, `QueueConcSpec` (`grep`: no `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by`, `extern`, `ofReduceBool`, `bv_decide`, `skipKernelTC`).
- CI evidence (not run by me): run `49663838712` on `176930a` (contains the Q6 commits): "Heavy proofs audit (roots, audit_heavy, axioms)" built `QueueConcSpec` in the sandbox, printed `concSeqSpec_proven depends on axioms: [propext, …]`, and ran the leanchecker replay; the job ended `success`. "Lean build and proof checks" also `success`.
- Real library: the spike (`spikes/queue-conc-seq`) agrees on all 1555 scripts of length ≤ 4, 9 kinds, three schedulers (copied from the README, not re-run). This meets the rule "test a proven statement against the real library". Answer: **yes**.

### Wrong-function test

- The statement did not change, so the earlier batteries still apply: `QueueBatteryConc` (18 rows) and `QueueBatterySync` break it with drop, double, LIFO, always-block and similar variants. A proof cannot make a statement hollow. **pass**.

### Notes on the proof

- The registry note of the row keeps the older "… Open." sentences of each batch before the final "PROVEN" sentence. It is a history and it ends correctly, but a reader can misread it (N3).
- `QueueFam.jpB_F`, `jpC_F` are marked superseded in their doc comments, as review 30 N4 asked. Closed.

Verdict entry 1: **FAITHFUL** (proven).

## 2. Track N6: `kernel.Resource.guaranteeCase.releaseOnFinError` (CE-0146)

### MIRROR

- `Resource#guaranteeCase` (`RS:593-608`): `gcRes res fin = .allocate (GLam.alloc res fin)`, the `Allocate` of `Resource.applyFull` (`RS:879-880`). `allocBody` evaluates `this.allocatedCase` (strict receiver, `:597`), then `poll(…)`, then builds `Bracket.guaranteeCaseIO (GSrc.pollAc …) pf` (`IO#guaranteeCase`, `IOS:523-530`, through `IOS:2026-2027`). Correct order.
- `pfCall` (`RS:597-607`): case `ocSucceeded (pair b _)` calls `finUse` (`fin(Succeeded(…))`, then `use_` = `ResourceUse.useUnitIO`) **first**, and only on `.ok p` builds `.handleErrorWith p (GLam.errH x)`. A throw of `fin` is `{ out := .throw e }` of the `pf` call, so of the `flatTap` function (`IOS:529`). This is the order of `RS:599`: the receiver `fin(…).use_` is evaluated before `.handleErrorWith`. Case `ocErrored e`: `finUse` then `handleErrorWith … handleUnit` (`:604`, `handleError(_ => ())`). Case `ocCanceled`: `finUse` (`:607`). Correct.
- `errH x` (`RS:599-601`): `flatMap (handleErrorWith (flatMap (pure x) (relErrK e)) handleUnit) (raiseK e)` = `ft.flatMap(_._2(Errored(e))).handleError(_ => ()) >> F.raiseError(e)` with `ft = IO.pure(x)`. `>>` is by-name `flatMap`. Correct.
- `relErrK e` applies the pair's release with `applyRelX` (the release is often `rel2`). Correct.
- Encoding limit (info): `Outcome.Succeeded(Resource.eval(ft.map(_._1)))` is `Val.ocSucceeded b`. A `fin` cannot use the inner resource; the witness and the difftest do not need it. Documented in the module.
- `cloCallX` (track flag (a)). I compared it line by line with `Resource.cloCall` (`Model/Resource.lean:348-380`). The `allocK` and `onErrorH` branches are the same text, with `applyRelX` for `applyRel`. `applyRel` and `applyRelX` agree on `.unit` (`unitIO = .pure .unit`) and `.const`. On `.user id`, `applyRelX` first tries `libRelApp`, but `UEnv.rx.user = idxEnv U.r.user` (`ResourceUse.lean:507-508`) routes `ULam` ids to `libRelApp` too, and `fnIndex` keeps odd ids; so the result is the same. They differ only on `.guarantee` (`rel2`, `RS:490`), where Phase 5 stops with fatal `notMirroredCode` 900002. The flag claim is correct. The difftest history (213 then 911 mismatches, then 57,500 agreeing) confirms that the first fix (`etaPair`, an extra `map` node) was wrong and this one keeps the step count.
- Inventory rows:
  - `kernel.Resource.guaranteeCase` (`RS:593`): `GLam.alloc`, `pfCall`. Yes.
  - `kernel.ResourceMonadCancel.guaranteeCase` (`RS:1447-1449`): `rfa.guaranteeCase(fin)`, a one-line delegate; the mirror of the target covers it (reproducer scenario C shows the same leak). Yes.
  - `kernel.Resource.applyFull` (`RS:879-880`): `Allocate(resource)` = `Res.allocate`. Yes (a constructor).
  - `kernel.Resource.use_` (`RS:230`): `useUnitIO`; `useAllocRoot_eq` proves that the root `useAllocRoot` is `useUnitIO` of the `Allocate`. Yes.
- Citations at `v3.7.1` checked: `RS:198-199`, `:230`, `:490`, `:593-608`, `:597`, `:599-601`, `:604`, `:607`, `:879-880`, `:1160-1161`, `:1447-1449`; `IOS:523-530`, `:525`, `:529`, `:2026-2027`; `MC:365-372`, `:447-455` (comment `:451-452`). All correct. Answer: **yes**.

### PROPERTY

- Sources: (a) twin inside the same method: the handler of `RS:599-601` releases when `fin` returns `Resource.raiseError(e)` (`mirror_raise_run`, reproducer T1); and `MC:451-452`, which defers the user call for exactly this reason. (b) the `use` Scaladoc (`RS:198-199`): "The resource is released as soon as the resulting `F[B]` is completed, whether normally or as a raised error". Both valid.
- `ReleaseOnFinErrorWith`: for every `REnv`, every `a rl fin g t v`, every fuel and pick list: if `acquire a = IO.pure(v)`, `EmitRelease r rl v g t`, and `fin(Canceled) = Resource.unit`, then (1) `fin(Succeeded) = Resource.unit` gives `Succeeded(())` and output `[t]`; (2) `fin(Succeeded)` throws non-fatal `e` gives `Errored(e)` and output `[t]`.
- Track flag (b): the three antecedents restrict the witness class. Pure acquire and emitting release: as review 30 (CE-0145). `fin(Canceled) = Resource.unit`: `IO#guaranteeCase` calls `finalizer(Outcome.canceled)` when it builds its program (`IOS:525`), on every run, so a `fin` that throws there fails every run before the acquire (X3 of track N5, not filed). The restriction removes that case and keeps the interesting one (a throw for `Succeeded` only); `fin(Errored)` stays free. Any general form of the statement implies this one on these inputs, so the refutation also refutes the general form. Accepted for a refuted row (review 30 precedent). A proven companion would need the general form (N5 of review 30 still applies).
- Case 1 is a real part of the promise: the release must run once on success. It gives the statement power against "always error", "always cancel" and "release twice".
- Public API: `Resource.make`, `Resource#guaranteeCase`, `use_`, `allocated`, `MonadCancel[Resource[F, *], Throwable].guaranteeCase` are public. Reachable. Answer: **yes**.

### SETTLED

- `guaranteeCaseReleasesOnFinError_refuted : ¬ guaranteeCaseReleasesOnFinError`: exactly the negation of the registered `prop` (`Registry.lean:1464-1466`). `refute_throw` instantiates the statement at `wR (.error e5)`, `0 0 4 3 101 (.nat 1)`, discharges `w_acq`, `w_emit`, `w_canc` (`rfl`), the pick list (`by simp`), and the run `mirror_throw_run` (`decide +kernel`, fuel 200: `Errored(UserError(5))`, output `[]`), then `[] ≠ [.nat 101]`. Sound by reading. No forbidden construct in the three new files.
- Bug record and reproducer: section 3. Answer: **yes**.

### Wrong-function test

- Fixed twin `GLam.allocFixed`/`pfFixed`/`deferUse`: case `Succeeded` = `(F.unit >> fin(…).use_).handleErrorWith {…}`. `fixed_throw_run`: `Errored(e5)` and `[101]`; `fixed_ret_run`: `Succeeded(())` and `[101]` (kernel). So the refutation comes from the receiver order, not from the statement. One input only; acceptable for a refuted row.
- `wrong_err` (always `Errored(77)`) and `wrong_cancel`: rejected by case 1 (`refute_ret`, kernel). `wrong_skip` (`this.use_`, never calls `fin`): `Succeeded` with `[101]` on the throwing input, rejected by case 2 (kernel). Never release: the v3.7.1 mirror. Release twice: case 1 needs `out = [t]` (argument). **pass**.

Verdict entry 2: **FAITHFUL** (refuted, CE-0146).

## 3. CE-0146 bug record, reproducer, difftest, audit

### Bug record and reproducer

- Required fields present: `id`, `title`, `priority` (low), `kind`, `area`, `files`, `functions`, `summary`, `likelihood`, `maybe_intended`, `reproducer`, `output` (v3.7.1, series/3.x, series/3.7.x), `expected`, `promised_by`, `cause`, `possible_fix`, `duplicates` (with queries), `lean`.
- `files` citations correct (section 2). `cause` cites `Resource.scala:507` for CE-0145; the strict call is on `:508` (`:507` is `case Frame(head, tail) =>`). Minor (N2).
- `likelihood` (low) and `maybe_intended` ("Unlikely"): honest. The record names the ordinary triggers (a partial function without a `Succeeded` case, an out-of-`F` side effect) and says that `Resource.raiseError` is safe.
- Track claim "PR #4630 does not fix it": on `origin/series/3.7.x` the line is still `fin(Outcome.Succeeded(Resource.eval(ft.map(_._1)))).use_.handleErrorWith { e =>` (`RS:598` there); on `origin/series/3.x` it is `RS:599`. Correct.
- Duplicates: queries recorded (7 issue queries, 2 PR queries, `git log -S`). My own checks: `gh search issues --repo typelevel/cats-effect` "guaranteeCase throws", "Resource guaranteeCase leak", "guaranteeCase finalizer exception": 0 results each; `gh search prs` "Resource guaranteeCase": 0 results. Agrees.
- Reproducer `reproducers/CE-0146/Repro.scala`: pinned `cats-effect:3.7.1`; scenarios (A) `use_`, (B) `allocated`, (C) `MonadCancel[RIO, Throwable].guaranteeCase` leak; twins T1 (`Resource.raiseError`) and T2 (a copy with `IO.unit >> …`) release; the last statement of `main` prints `REPRODUCED CE-0146` or `NOT REPRODUCED CE-0146`. T2 uses `Resource.applyFull` and `allocatedCase`, both public. Recorded outputs: `REPRODUCED CE-0146` on all three versions (copied from the record, not re-run).

### Difftest

- New node `rGuaranteeCase(res, succ, other)`: Scala `res(r0).guaranteeCase { case Succeeded(_) => res(succ).map(_ => ()); case _ => res(other).map(_ => ()) }`. `res(succ, env)` is evaluated inside `fin`, so an `RThrow` there throws from `fin`. `typecheck.py` allows `rThrow` only at the top of `succ`/`other`. Consistent with the Lean side (`finUse`).
- Generator `tpl_res_gc` has weight `tpl_resGc = 0.0` by default and is guarded before its RNG is made. The default cases do not change (the note gives a SHA-1 check of 500 cases), so the self-test is not affected. The CI coverage of the node is the fixed file `resgc.jsonl` (146 cases; 73 replay agree, 73 TestControl unsupported in Lean, as `resthrow.jsonl`), added to both CI lists (additive change only).
- Agreement (copied from the note, not re-run): 57,500 of 57,500 cases with `--set tpl_resGc=3.4`, seeds 181–184, `rGuaranteeCase` in 50,734. Meets the 50,000-case rule with several seeds. The two earlier runs found model bugs (213, then 911 mismatches); the model was fixed, no generator case was deleted. Mutation check (fixed twin in `Translate`): 22 mismatches. Correct method.
- Note (info): with weight 0 the random generator in CI never draws the node. A regression in `rGuaranteeCase` that the 73 fixed replay cases miss is found only by a manual `opcount.py --set` run (N4).

### CE-0145 follow-up audit and task 2 (track flag (d))

- Follow-up table: G5 (kernel default `guaranteeCase`), M2 (`mapK` + `allocated`), E1/S1/H1/R1/U1 leak on v3.7.1 and series/3.x and release on series/3.7.x, so they share the CE-0145 root cause (`allocatedCase`, fixed by PR #4630). G1–G3 leak on all three versions: a separate site, CE-0146. The classification follows from the version pattern. Sound.
- `RS:509` citation (track flag (c)). **The track's claim is wrong.** At `v3.7.1` (`git show v3.7.1:…Resource.scala`): `:508` is `poll(continue(head(b), tail, rel2))`, `:509` is `.onCancel(rel(ExitCase.Canceled))`, `:510` is `.onError { … }`. Review 30 cited `:509` correctly. On `origin/series/3.7.x` (with PR #4630) the same `.onCancel` is on `:508`; the track probably read that branch. The wrong correction is in the N6 raw note (a record; not changed) and in `wiki/methodology/phase8-search.md` row F4 (corrected by this review). `bugs/CE-0145.yaml:88` also says `.onCancel (:508)` and `.onError (:509-510)`; correct is `:509` and `:510` (N1).
- Race rule 3 (R3): `GS:378-390` says that a `Canceled` winner returns the loser's result; the code (`GS:401-422`) runs `f.cancel *> f.join`, so the loser is canceled first. `f368f52b92` (2023-02-21, ancestor of v3.7.1, "Corrected handling of self-cancelation within `timeout`") changed `poll(f.join).onCancel(f.cancel)` to `f.cancel *> f.join` and changed `GenSpawnLaws` in the same commit; the Scaladoc was not changed. Issue #3456 ("Introduce \"inclusive\" `race` as new default semantic") is open. The code change is deliberate (laws changed with it); only the doc is stale. "Deliberate, not stated" is sound under `AGENTS.md` ("known deliberate behaviour is not a bug"). A doc-only record is possible but low value; not required.
- B3, F1, M1 probes: the claims match the code I read (`IO.scala:1732-1733` `both` uses the default). No objection.

## 4. Inventory and registry

- Four rows `todo` → `modelled`, each with `kernel.Resource.guaranteeCase.releaseOnFinError` in the last column, and each named in the entry's `rows`. Covered (section 2).
- `heavyModules` (`RegistryHeavy.lean`) and the `HeavyProofs` roots (`lakefile.lean:171-174`) both list `QueueFam3`, `QueueConcCore`, `QueueConcChild`, `QueueConcSpec`.

## 5. Review 30 conditions and CI (state at 2026-12-16 02:10 UTC)

| Run | Workflow | Commit | State |
|---|---|---|---|
| `49642895715` | CI | `67b463b` | cancelled (superseded) |
| `49654031161` | CI | `631a34f` | cancelled |
| `49663838712` | CI | `176930a` (contains `67b463b` and Q6) | **failure**: only "Difftest runner (Scala)": `run.sh: could not read the class path from sbt` after `waiting for lock on /home/runner/.sbt/boot/sbt.boot.lock` (infrastructure; no self-test time printed). Scala tests 1509/1509 passed. "Lean build and proof checks", "Heavy proofs audit" (with `QueueConcSpec`), "Twin checks aggregate" and every heavy module job: success |
| `49698787403` | CI | `8d93d3d` | queued |
| `49651455308` | Paranoid (heavy), sharded | `20983d5` (branch `track-k2`) | in progress; "Kernel nanoda, shard 0" and "Kernel lean-paranoid, shard 6" failed |

- Self-test time: 42.1 s on `8090c36` (last green Difftest job). The N6 generator part is off by default, so the time should not grow.
- **C1 (review 30) open**: no green CI on a commit with `67b463b`. Replaced by the new C1.
- **C2 (review 30) open**: no paranoid run on a commit with `67b463b`; the K2 sharded workflow is not merged and its runs have kernel failures. Replaced by the new C2.
- Review 30 notes: N1 done (`67b463b`). N2 done in the N6 audit (F4 row), but with the wrong line (corrected here). N3 not needed now. N4 closed (section 1). N5 still applies (also to CE-0146). N6 (self-test time): see C1.

## 6. Gate judgment

**Batch 8.11: PASS on conditions C1, C2.** No blocker. Track Q6 proved `std.Queue.Concurrent.seqSpec` for all `ConcAny` kinds, all scripts and all schedules with a generic coupling proof whose interface obligations are stated on the real step relation; the child and root chains use the real ops and the real decoder equations; CI built and replayed the theorem. Track N6 found CE-0146: `Resource#guaranteeCase` evaluates `fin(Succeeded(…)).use_` as the receiver of `.handleErrorWith`, so a `fin` that throws leaks the resource, also under `use`, on all three branches. Mirror, statement, refutation, fixed twin, wrong functions, difftest, bug record and reproducer meet sections 1–6 of `AGENTS.md`. The track's correction of the review 30 line citation is wrong; review 30 was right.

## Blockers

None.

## Conditions

- **C1** (batch 8.11 gate; replaces review 30 C1): CI green on `8d93d3d` (run `49698787403`) or on a later commit that contains it: "Lean build and proof checks" (`ResourceGuarantee`, `ResourceGuaranteeCase`, the difftest decoder `#guard`s), "Difftest runner (Scala)" (`rGuaranteeCase`, `resgc.jsonl` in both lists, self-test **within its 60 s bound**), "Heavy proofs audit" (`QueueFam3`, `QueueConcCore`, `QueueConcChild`, `QueueConcSpec`), inventory and wiki checks. If the Difftest job fails again on the sbt boot lock, record the log line and rerun; do not change the job or the bound.
- **C2** (replaces review 30 C2): one `paranoid.yml` run and one sharded `paranoid-heavy.yml` run (after the review of the track K2 workflow) on a commit that contains `8d93d3d`, so with the four new heavy modules; record each kernel's result in `raw/`. A kernel that rejects a constant is a blocker. A coverage-check failure or a timeout: record it with the log line; fix the tool, not the check. The K2 runs so far (`49555466426`, `49651455308`) have shard failures; find their cause before C2 can close.

## Notes

- N1 (low): `bugs/CE-0145.yaml:88` cites `.onCancel (:508)` and `.onError (:509-510)`; at v3.7.1 they are `:509` and `:510` (`:508` is `poll(continue(…))`). Fix in the record.
- N2 (low): `bugs/CE-0146.yaml` `cause` and the wiki F1 row cite `Resource.scala:507` for the CE-0145 strict call; `:507` is `case Frame(head, tail) =>`, the call is on `:508`. Use `:508` (or `:507-510` for the case).
- N3 (low): the registry note of `std.Queue.Concurrent.seqSpec` keeps the "… Open." sentences of earlier batches before "PROVEN". Shorten the note to the proof summary and link the history (wiki `phase8-proofs.md`), or prefix the history with "History:".
- N4 (info): the `rGuaranteeCase` generator is off by default; CI checks the node only through the 73 fixed replay cases. Run `opcount.py --set tpl_resGc=3.4` (50,000 cases) again after a change to `ResourceGuarantee`, `ResourceUse` or the `Resource` interpreters.
- N5 (info): verify line citations at the pinned tag with `git show v3.7.1:<path>`; a snapshot of `series/3.7.x` is one line off in `allocatedCase`.
- N6: confidence 0.85. Facts come from reading code, diffs, remote refs and `gh` output, not from a build. CI on `8d93d3d` was queued. Difftest agreement, the mutation check, reproducer outputs and the spike results are copied from the track notes, not verified. The Q6 proof is checked by CI on `176930a`, not by me.

## Metrics

- This batch: 2 rows judged: 2 FAITHFUL (1 proven: `std.Queue.Concurrent.seqSpec`; 1 refuted: `kernel.Resource.guaranteeCase.releaseOnFinError`).
- Phase 8 (reviews 21–31): 33 distinct rows judged: 33 FAITHFUL (5 proven, 13 refuted, 15 open), 0 HOLLOW (review 30 count plus 1 new row; the Q6 row moves from open to proven).
- Registry (all phases): 126 entries; 8 proven, 25 refuted, 93 open (recounted).
- Inventory: 4 rows `todo` → `modelled` (`kernel.Resource.guaranteeCase`, `kernel.ResourceMonadCancel.guaranteeCase`, `kernel.Resource.applyFull`, `kernel.Resource.use_`).
- Bug records: CE-0146 new (CE-0147..CE-0159 unused).
- Difftest (from the track note): 57,500 cases, 4 seeds, all agree (`rGuaranteeCase` in 50,734). Fixed cases `resgc.jsonl`: 146 (73 replay agree; 73 TestControl unsupported in Lean).
