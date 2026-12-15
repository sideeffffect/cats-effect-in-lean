# Review batch 27 notes (2026-12-15): Phase 8 batch 8.7 gate

Source: own work of the independent reviewer. Review file: `review/2026-12-15-review-batch-27.md`. Range `a1ad8c7..a1af71d`. Read only; no build, Lean, sbt or scala-cli run.

## Verdicts

- `core.IO.timeoutTo.uncancelableNoFallback` (refuted, CE-0143): FAITHFUL. `d = 0` is an edge input of ordinary public API use (`IO.sleep` of a non-positive duration is `IO.cede`, `IOFiber.scala:961-979`).
- `core.IO.timeoutTo.uncancelableNoFallback.pos` (open): HOLLOW. The conclusion is only "token 0", so a `timeoutTo` that always errors or never runs the source meets it; no companion is named. Fix: add the Scaladoc's "will return the source's outcome" (`IO.scala:833-835`), for example outcome inclusion in the program without the timeout. The model has virtual time only (time moves when nothing is ready), so a proof would not cover the real runtime.
- `std.Queue.Concurrent.seqSpec`, `std.Queue.Async.seqSpec`: note-only changes; last verdicts stand. `QueueDec.decQ_objId` discharges the decoder equations for the real object id (no copy); the `QueueChild` segments are over free data; `QueueChild` is heavy, `QueueDec` is light with no `import Lean`.

## Facts checked

- Citations at v3.7.1: `timeoutTo` sentence `IO.scala:840` (the track cited `:843`); `GenTemporal.scala:86`, `:121` (cited `:85`, `:120`); "always wait" for `timeoutTo` `IO.scala:833-834`.
- Duplicate search (`gh search issues --repo typelevel/cats-effect`): "timeout uncancelable", "timeoutTo uncancelable", "timeout zero", "TimeoutException uncancelable", "sleep 0 cede timeout": 0 results; 22 issues with "timeout" in the title: none matches. Read and unrelated: #3396, #420, #4489, #4553. Related: #4488 (closed, completed), PR #3123 (closed), #4731 (open, other defect).
- CI: `49466830391` on `a1ad8c7` success (closes review 26 C1); `49542909755` on `a1af71d` pending; sharded paranoid-heavy run `49538334680` on branch `track-k2` (`e8dda5d`, contains `221ce4d`, not `a1af71d`) in progress.

## Gate

Batch 8.7: PASS on C1 (CI on `a1af71d`), C2 (fix the `.pos` statement before any proof), C3 (both paranoid workflows on a commit that contains `a1af71d`; replaces review 26 C3). Review 26 C1 and C2 closed; C3 replaced.
