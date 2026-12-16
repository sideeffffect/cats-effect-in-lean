# Review batch 33 notes (2026-12-16): Phase 8 batch 8.13 gate

Source: own work of the independent reviewer. Review file: `review/2026-12-16-review-batch-33.md`. Range `7715b99..0347a04` (track K2 workflow files excluded). Read only; no build, Lean, sbt, scala-cli or difftest run.

## Verdicts

- `std.Queue.twinSeq` (open, false in the model): FAITHFUL (statement). `twinSeq_false_model : ¬ twinSeq` reads as sound (cap 2, pair `(unboundedConc, unbounded)`, `replicate (intMax + 1) (offer unit)`; `concProgress` gives a blocked Concurrent run; `asyncSeqSpec_proven` makes every Async run done). `open` is the correct status: `refuted` needs a reproducer (about 2^31 cells, above the 20 GB rule), `proven` is impossible.
- `std.Dispatcher.futureHoldsResult` (open): FAITHFUL (statement). Variant 0 of `Std/Dispatcher.lean` unchanged (new tags 17, 59, 60; `innerEff` picks `E.promW` only for `v = 34, 35`). `futureValue_v34`, `futureValue_v35` are exact negations of the variant statements on the R01 input.
- `std.Dequeue.zeroCapacityFifo` (refuted, CE-0148): FAITHFUL. `ZeroFifoT` is a fair reading of `QueueSuite.scala:155-167` (sleep `2k` = 10 ms for k = 5; every `k`, fuel, schedule). Track D mirror unchanged. Reachable through `Dequeue.bounded(0)`, `offer`, `take`.

## Facts checked (Scala at v3.7.1, `git show`)

- `Queue.scala:101-103` (`unboundedForConcurrent = boundedForConcurrent(Int.MaxValue)`, `private[effect]`), `:105-106` (`UnboundedAsyncQueue`), `:160-167` (public `unbounded` picks by instance), `:31-33` (FIFO Scaladoc), `:437-446` and `:441` (`if (size - 1 < capacity)` before the release of an offerer).
- `Dequeue.scala:27` (`extends Queue`), `:71-73` (`assertNonNegative`), `:163` (`size < capacity`), `:180` (`offerers.enqueue(offerer)`), `:208-212` (take the element and release the next offerer, no check).
- `QueueSuite.scala:141` (`boundedQueueTests`), `:155-167` (the zero-capacity FIFO test). `DequeueSuite.scala:73-154`: three zero-capacity tests, none on the order of waiting offerers.
- `Dispatcher.scala:343-349` (`Unstarted` → `CancelRequested(latch)`), `:453-454` (worker completes the latch, skips the task).
- `IO.scala:523-530` (`guaranteeCase`, `.reportError` at `:527`), `:605-606` (`onError` = `handleErrorWith`), `:2026-2027` (`asyncForIO.guaranteeCase` forwards); `kernel/.../MonadCancel.scala:365-372` (default `guaranteeCase`, `handleError(...)(_ => ())`).
- `Model/Step.lean:1134-1141`: auto-yield when `autoCedeIters - 512 ≤ 0`; matches `GoodResR` (`a ≤ cancelationCheckThreshold`) and `show a ≤ 512` in `QueueProg.goodResR_of_mStep`.
- Registry recount (`status :=`): 129 entries, 9 proven, 27 refuted, 93 open (`Registry.lean` 111: 2/21/88; `RegistryHeavy.lean` 18: 7/6/5).
- CI (2026-12-16 06:30 UTC): run `49715771495` on `3ad2cc1` success (204 jobs): review 32 C1 met. `paranoid.yml` `49726401622` on `277680e` success; sharded `paranoid-heavy.yml` `49726404850` on `277680e` in progress. `277680e` contains Q8 (`98d354c`), not N8. CI `49734398690` on `0347a04` pending.

## Gate

Batch 8.13: PASS on C1 (CI green on `0347a04` or later, heavy audit of `DispatcherValue` (R01–R04), `DequeueZeroFifo`, `MultiFiberProg`, `QueueProgPos`, `QueueProg`, `QueueTwinSeq`) and C2 (both paranoid workflows on a commit with `0347a04`; the three QUESTIONS.md Q7 pairs do not block if they are the only red jobs and every new module is green on all six kernels).

## Notes for the next batch

- N1: state a `twinSeq` variant for scripts with at most `intMax` offers (AGENTS.md section 6), open, for the next Q track.
- N2: `twinSeq` note: add the public reach (non-`Async` `F` only).
- N3: CE-0148: reproducer k = 4 or kernel run k = 5; `ordinary_inputs` is one run; optional fixed Dequeue variant.
- N4: `futureHoldsResult` note: execution is the subject of other entries.

## Lessons

- A statement that is false only for an input that no reproducer can reach stays `open` forever. Register the ordinary-input variant at the same time, so the project has a row that it can settle.
- A test that the maintainers run on one implementation of a trait is a ready statement for every other implementation of that trait (CE-0148). Check the sibling test suites for the same test before filing.
- A value statement ("when X ended with r, the Future holds r") is met by code that never runs X. Name the entry that covers execution in the note.
