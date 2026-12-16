# Review batch 31 notes (2026-12-16): Phase 8 batch 8.11 gate

Source: own work of the independent reviewer. Review file: `review/2026-12-16-review-batch-31.md`. Range `631a34f..8d93d3d`. Read only; no build, Lean, sbt, scala-cli or difftest run.

## Verdicts

- `std.Queue.Concurrent.seqSpec` (proven, `QueueConcSpec.concSeqSpec_proven`): FAITHFUL. The theorem type is `Props.Phase7.Queue.concSeqSpec` (props file not changed). `QQ r s₀` is the conclusion of `SeqSpec`; `ruleK` agrees with `ruleOf` on every `ConcAny` kind. `ChildI` cannot make the proof hollow: every child position must make a real `MStep` over `qenv`, `init` must hold at the real start state, and the end cases carry the spec equalities. `childA`/`childS` use the `QueueFam`/`QueueFam2` chains with `decQ_objId`/`decS_syncObjId`; the root chains use the real `rootIO k`.
- `kernel.Resource.guaranteeCase.releaseOnFinError` (new, refuted, CE-0146): FAITHFUL. `pfCall` mirrors `Resource.scala:597-607`; `fin(...)` is called before the `handleErrorWith` node is built, as `:599`. `cloCallX` differs from Phase 5 `cloCall` only in the `RelFn.guarantee` case of `applyRel` (Phase 5: fatal `notMirroredCode`); the `.user` case agrees because `UEnv.rx.user = idxEnv`, which routes `ULam` ids to `libRelApp` too.

## Facts checked

- `Resource.scala` at v3.7.1 (`git show v3.7.1:...`): `:508` `poll(continue(head(b), tail, rel2))`, `:509` `.onCancel(rel(ExitCase.Canceled))`, `:510` `.onError`. **Review 30 was correct** to cite `:509` for the eager `rel(Canceled)`. The track N6 note's correction (":509 is `.onError`, the eager call is at `:508`") is wrong; on `origin/series/3.7.x` (PR #4630) the lines move up by one (`:508`), which explains the error. `bugs/CE-0145.yaml:88` also cites `:508`/`:509-510` (should be `:509`/`:510`).
- Other citations at v3.7.1 correct: `Resource.scala:198-199`, `:230`, `:593-608`, `:599-601`, `:879-880`, `:1160-1161`, `:1447-1449`; `IO.scala:523-530`, `:2026-2027`; `MonadCancel.scala:365-372`, `:447-455`; `GenSpawn.scala:378-422`.
- `f368f52b92` (2023-02-21, ancestor of v3.7.1) changed `race` from `poll(f.join).onCancel(f.cancel)` to `f.cancel *> f.join` and changed `GenSpawnLaws`; the race Scaladoc rule 3 was not changed. Issue #3456 is open ("Introduce \"inclusive\" `race` as new default semantic").
- `gh search issues --repo typelevel/cats-effect` "guaranteeCase throws", "Resource guaranteeCase leak", "guaranteeCase finalizer exception": 0 results; `gh search prs` "Resource guaranteeCase": 0 results.
- Registry recount (`status :=`): 126 entries, 8 proven, 25 refuted, 93 open (`Registry.lean` 111: 2/21/88; `RegistryHeavy.lean` 15: 6/4/5).
- CI run `49663838712` on `176930a` (contains the Q6 commits and `67b463b`): "Lean build and proof checks", "Heavy proofs audit" (sandboxed build of `QueueConcSpec`, axioms `propext`, `Classical.choice`, `Quot.sound`, leanchecker replay), "Twin checks aggregate": success. "Difftest runner (Scala)" failed: `run.sh: could not read the class path from sbt` after `waiting for lock on .../sbt.boot.lock` (infrastructure, no self-test time printed). Run `49698787403` on `8d93d3d` queued. K2 paranoid-heavy run `49651455308` on `20983d5` (branch `track-k2`): in progress, 2 kernel shard failures so far.

## Gate

Batch 8.11: PASS on C1 (CI green on `8d93d3d` or later, difftest self-test within 60 s) and C2 (both paranoid workflows on a commit with the new heavy modules).

## Lesson

- Verify a line citation at the pinned tag with `git show <tag>:<path>`. A snapshot of another branch can shift lines by one, and a "correction" of a correct citation then spreads to the wiki.
- A generic proof over an interface (`ChildI`) is safe when the interface's obligations are stated on the real step relation (`MStep` over the real environment) and on the real start state. Then a wrong instance cannot be built; it is not necessary to read every instance to trust the theorem.
- An invariant may keep fewer facts about a state that never runs again (`CL.blocked`): weaker is sound, if the remaining facts give the conclusion.
