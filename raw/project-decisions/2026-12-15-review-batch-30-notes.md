# Review batch 30 notes (2026-12-15): Phase 8 batch 8.10 gate

Source: own work of the independent reviewer. Review file: `review/2026-12-15-review-batch-30.md`. Range `7fce046..67b463b`. Read only; no build, Lean, sbt or scala-cli run.

## Verdicts

- `kernel.Resource.allocated.releaseOnError` (new, refuted, CE-0145): FAITHFUL. Mirror `Model/Resource.lean` `Clo.allocK` calls `r.bind head b` before it builds the `onCancel`/`onError` frames, as `Resource.scala:507-510` evaluates `continue(head(b), ...)` before `.onCancel`/`.onError`. Inventory rows `allocated`, `allocatedCase`, `make`, `flatMap` are covered by the mirror. Pure acquire and emitting release are witness-class restrictions (acceptable for a refutation; a proven companion needs the general form). Fixed twin (PR #4630 shape) meets both cases; always error, always cancel, never call `f`: rejected (kernel).
- `std.Queue.Concurrent.seqSpec`: note-only change, accurate; last verdict stands.

## Facts checked

- Citations at v3.7.1: `Resource.scala:156-196`, `:207-208`, `:388-389`, `:396-397`, `:404-412`, `:464-531`, `:485-513`, `:507-510`, `:518-523`, `:533-552`, `:900-902`; `MonadCancel.scala:447-455`, `:365-370`; `IO.scala:523-530`, `:1826-1830`; `IOFiber.scala:280-286`, `:325-331`, `:399-405`, `:570-576`, `:760-767`, `:1058-1063`, `:1099-1102`, `:1366-1375`; `Supervisor.scala:131-134`; `Dispatcher.scala:250-254`.
- PR #4630 (`2f9420145f`, merged 2026-10-12) is an ancestor of `origin/series/3.7.x` (`518f1bd085`), not of `origin/series/3.x` (`afba151302`). series/3.7.x has `(poll(F.unit) >> continue(head(b), tail, rel2))`; series/3.x still has `poll(continue(head(b), tail, rel2))`. Remote refs of the local checkout, fetched 2026-12-14.
- `gh search issues --repo typelevel/cats-effect`: "allocated flatMap throws release", "allocatedCase leak", "Resource map exception release": 0 results. `gh search prs` "allocatedCase throw": 0 results.
- `FamFrame.pauseEntry` equals the entry of `Sched.preemptRun` and `SingleFiber.yieldX`.
- Root chains with a precondition start at `j0`, `jp4` or `jp7` only; `jp7_jp8_F` writes the cell in its last step (`TrR`: the root owns no heap field). The Q3 done paths at `jp1`..`jp3`, `jp5`, `jp6` are not needed. `QueueFam.jpB_F`, `jpC_F` keep multi-step preconditions (superseded).
- `res_make_done` only changes the new appended template; it removes never-ending acquires before the throw, which agreed. Bound not changed.
- CI: run on `7fce046` failed only in "Difftest runner (Scala)": `FAIL: self-test time 60.2 s` (bound 60 s). Earlier times 54.8, 46.4, 42.6 s. Run on `8090c36` in progress, `67b463b` pending. K2 sharded heavy paranoid run on `71bcf4a` in progress.
- Registry recount: 125 entries, 7 proven, 24 refuted, 94 open.
- Wiki error corrected: `resource-use-both-model.md` said the PR #4630 twin uses `F.defer`; it uses `poll(F.unit) >> continue(...)`.

## Gate

Batch 8.10: PASS on C1 (CI green on `67b463b`, including the difftest self-test within 60 s; replaces review 29 C1) and C2 (both paranoid workflows on a commit with `67b463b`; replaces review 29 C2).

## Lesson

- A strict argument in Scala runs user code before the handler that the same expression adds. Read the order of evaluation of `f(g(x)).onError(...)`, not only the presence of a handler.
- For a refuted row, a narrower antecedent (a simpler witness class) is acceptable and makes the refutation stronger; for a proven row, the same antecedent would make the claim weaker and needs a documented reason.
- A time bound that a job meets with a small margin fails on a slower runner. Record the measured time of each CI run when a change adds generator work.
