# Phase 8 track N5 notes (batch 8.10, 2026-12-15)

Own findings of the track N5 agent. Task: decision 91 ([batch 8.10 start](2026-12-15-phase8-batch10-start.md)). Site list: [track N5 audit](2026-12-15-phase8-track-n5-audit.md).

## Result

- One new bug: **CE-0145** (`bugs/CE-0145.yaml`). Registry `kernel.Resource.allocated.releaseOnError`, refuted. Inventory rows `kernel.Resource.allocated`, `allocatedCase`, `make`, `flatMap` → `modelled`.
- No duplicate of CE-0144: the only other run-loop gap (`scheduleOnForeignEC`) needs a throwing `ExecutionContext#execute`; not filed.
- Ids used: CE-0145 only. Codec namespace used: 160 (`AX`, the fixed twin's `allocated` wrapper). 161–164 unused. Collision check (`grep -rnE` for `def *ns : Nat := 1[56][0-9]` and `cloVal 1[56][0-9]` over `CatsEffectInLean` and `tools`): 150–154 are used (`ParTraverseFinalizers`, `ParTraverseFixed`, `TimeoutUncancelable`, `DeferredOnce`, `IOLocal`); 160–164 had no use.

## Model probe (before the statement)

`allocatedIO` (`Model/ResourceUse.lean`) on `make(pure 1)(emit 101).flatMap(throw 5)`: `Errored(5)`, output `[]` (no release). `useIO` on the same resource: output `[101]`. The model has the bug because `allocatedCase` (Phase 5 mirror) calls `r.bind f v` in the same step as the `Allocate` frame, before the `onCancel`/`onError` frames are pushed, as `Resource.scala:507-510` does.

## Lean

- Statement `ReleaseOnErrorWith envOf rootOf`: for a pure acquire and a release that emits `t`: if `f v` returns `pure w`, the summary is `succeeded (w, fin)` with no output; if `f v` throws a non-fatal `e`, the summary is `errored e` and the output is `[t]`. `allocatedReleasesOnError := ReleaseOnErrorWith mirrorEnv mirrorRoot`.
- Hypotheses: pure acquire, emitting release: these restrict the witness class, they are not preconditions of the library (the leak needs neither). The success half rules out "always error"; the output half rules out "never release".
- Proofs: `allocatedReleasesOnError_refuted` (witness run, fuel 100, `decide +kernel`); fixed twin `fixed_throw_run`, `fixed_ret_run`; wrong functions `wrong_err`, `wrong_cancel`, `wrong_skip`. A sanity `decide` that the leak observation passes the release check was rejected by the kernel (so the check is real). Axioms: `propext`, `Quot.sound`. Module build 2.6 s (not heavy).

## Reproducer

`reproducers/CE-0145/Repro.scala` (scala-cli). Output in the bug record: v3.7.1 and series/3.x (snapshot 3.7.1-89-de84c01) `REPRODUCED CE-0145`; series/3.7.x (3.7.1-15-2f94201, with PR #4630) `NOT REPRODUCED`. The kernel at series/3.x head `afba151302` differs from the snapshot only in two import lines.

## Difftest

- New node `rThrow` (only as `rFlatMap.k`). Scala: `throw UserError(c)` when the function runs. Lean: `TrErr.userThrow`, re-raised by `Env.ofTr` as the user's exception.
- Small run (seed 161, 200 cases, `tpl_resThrow` boosted 33×): 200 agree.
- Mutation check: Scala `RThrow` changed to `Resource.raiseError` (the release then runs on every path): many mismatches in 300 cases of seed 162 (trace/outcome). So the node is sensitive to the bug. Restored after the check.
- Fixed cases `difftest/cases/resthrow.jsonl` (`gen_resthrow.py`, 56 cases, 28 replay + 28 TestControl). Real library (`resthrow.expected.jsonl`): `make`, `map`, `pure` shapes under `allocatedCase`/`allocated` end `errored 5` with trace `[1]` (no `101`); under `use`: `[1, 101]`; shape `two` under `allocated`: `[1, 2, 101]` (the inner release `102` leaks, the outer one runs); `both`: every release runs. `drive.py check`: 28 replay cases agree; the 28 TestControl cases are `unsupported` on the Lean side (as `iolocal.jsonl`). Added to the two CI fixed-file lists.
- Full runs (`opcount.py --n 17000 --boost tpl_resThrow=33`, one seed per run, `MemoryMax=20G`): seed 161 17,000/17,000 agree (2,272 s), seed 162 17,000/17,000 (1,640 s), seed 163 17,000/17,000 (2,262 s). Agreeing cases per op over 51,000: rThrow 44,511, rUse 23,997, allocatedCase 18,573, rAllocated 14,852, rBoth 9,620. No unsupported, no other bin.
- Self-test failure after the runs: `blocked + fuel outcomes 25.2% < 25%` (baseline without the append 24.7 %). Cause: `res_make` can give an acquire that never ends (`never`, `async` with no callback), so the appended part blocks and the throw never runs (3 of 600 cases: succeeded → blocked). Fix: `res_make_done` (acquire `pure`, 30 % after a `cede`) for the `make` directly before the throw; the 3 cases then end `errored`, blocked share 24.7 %, self-test passes (47.6 s). The gate was not changed. Confirmation run with the final generator (seeds 171-173, 6,000 each, same boost): 18,000/18,000 agree; rThrow 15,776, rUse 8,552, allocatedCase 6,282, rAllocated 5,118, rBoth 3,496.
- Scala suite (`sbt -batch test` through a script): 1,509 passed, 0 failed.

## Decisions

- CE-0145 is not a duplicate of CE-0144: other file (kernel `Resource`), other cause (strict argument before the handler; the run loop does catch the throw), other effect (leak, not a hang).
- Not filed: X1–X3 of the audit (reasons there). `IO#guaranteeCase` building `finalizer(Outcome.canceled)` at once: a release function with a non-exhaustive match that omits `Canceled` throws `MatchError` after the acquire in every `bracketCase`, and the resource leaks; but the failure is deterministic (every call), the compiler warns (sealed `Outcome`), and IO and the kernel default agree. Recorded, not filed.
- Part 2 areas (Resource cancel order, race/both, Ref/MapRef, Dispatcher/Supervisor): read for user-code calls only (audit table); no further candidate stated in this track.
