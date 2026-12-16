# Review batch 32 notes (2026-12-16): Phase 8 batch 8.12 gate

Source: own work of the independent reviewer. Review file: `review/2026-12-16-review-batch-32.md`. Range `b673475..3ad2cc1`. Read only; no build, Lean, sbt, scala-cli or difftest run.

## Verdicts

- `std.Dispatcher.canceledFutureFails` (new, refuted, CE-0147): FAITHFUL. Variant 0 of `Std/Dispatcher.lean` is unchanged: the diff adds only new constructors (`E.promF` tag 16, `DL.promBodyF` tag 58), `cancelExErr` (9000005), and `if c.v == 33 then E.promF … else E.prom …` in `innerEff`. Statement = statement 8 inputs (`cancelInp`, `par = true`, `d ≥ 1`, `Hyp`), conclusion `futFailed` on every done run. Refuted on R29; fixed twin 33 meets it on R35; variants 5, 7 break it.
- `std.Queue.Async.seqSpec` (proven, `QueueAsyncSpec.asyncSeqSpec_proven`): FAITHFUL. Statement unchanged. `AsyncAny` is the factory's routing (`Queue.scala:74-91`, `:196-200`): only `1 < cap < 65534` builds `BoundedAsyncQueue`/`DroppingAsyncQueue`; cap 0 → `synchronous`, cap 1 → `boundedForConcurrent`. `Blk1D` (one cont cell, no handle) matches `F.cont` (`Q:635`), `F.async` (`Q:803`), `F.asyncCheckAttempt` (`Q:907`), all one `IOCont` in `IO` (`IO.scala:1353-1368`, `:1418-1431`, `:1548-1549`). Q6 theorem type unchanged.

## Facts checked

- `gh issue view 2448 -R typelevel/cats-effect`: "Make dispatcher safer", open since 2021-10-21, author `Baccata`, no labels, no milestone. Points: product components lost, coproduct components keep the call from returning, self-cancel keeps the call from returning. External cancel not named. Comment `djspiewak` 2022-06-19: removed from 3.4.0, the OP's mechanism ("algebraically splitting effect layers") "requires a lot more thought". So the N7 correction of track P7D is right, but CE-0147 overstates "maintainers".
- `gh issue view 3396`: "Timeout on a canceled IO", closed 2023-02-25: same as N7 T1–T4.
- `gh search issues --repo typelevel/cats-effect`: "unsafeToFutureCancelable future never completes", "Dispatcher cancel result future", "Dispatcher CancellationException", "promisory": 0 results. `gh search prs` "Dispatcher cancel future": 0 results.
- Citations at v3.7.1 correct: `Dispatcher.scala:62-66`, `:300-321`, `:316-319`, `:343-349`, `:351-356`, `:422-430`, `:453-454`, `:615-621`; `IO.scala:517`, `:523-530`, `:1092-1102`; `Queue.scala:74-91`, `:160-167`, `:196-200`, `:598-606`, `:635`, `:782`, `:803`, `:871-876`, `:907`.
- `40a7dde791` (2024-08-22, "Add reportError helper and use it for onError") and `4764d05e48` ("Use reportError when applicable"): the intent is to keep the primary error and report the finalizer's error. A finalizer function that throws bypasses it (N7 F1).
- Registry recount (`status :=`): 127 entries, 9 proven, 26 refuted, 92 open (`Registry.lean` 110: 2/21/87; `RegistryHeavy.lean` 17: 7/5/5).
- CI (2026-12-16 04:20 UTC): run `49698787403` on `8d93d3d` in progress, its "Difftest runner (Scala)" failed (log not yet available); run `49715771495` on `3ad2cc1` pending; no run has built the new heavy modules. K2 sharded paranoid run `49651455308` still in progress on `track-k2`.

## Gate

Batch 8.12: PASS on C1 (CI green on `3ad2cc1` or later, with the heavy audit of the four new modules and the cause of the `8d93d3d` Difftest failure recorded) and C2 (both paranoid workflows on a commit with `3ad2cc1`).

## Lesson

- An upstream issue is evidence for "known" only for the cases it names. Read its points before a "known" label is put on a whole class (track P7D put the external cancel under #2448; #2448 names only self-cancel). Also check who wrote it and what a maintainer comment refers to before calling it a maintainers' defect list.
- A refutation that asks for a strong conclusion ("failed") can rest on a weaker invariant ("completed"): check whether the counterexample also refutes the weak form. If yes, the refutation does not depend on the open harness property.
- A restriction like sequential consistency is small for a harness where one fiber at a time uses the object and the hand-off (join) orders memory; say so when it is the case.
