# Track D: CE-0121 gap in the track Q Queue model, merge with track M (2026-12-14)

Source: own work, track D (orchestrator review item 2 and merge request, 2026-12-14).

## Open item: CE-0121 also affects Queue.unbounded

- `QueueSource.tryTakeN` (`std/shared/src/main/scala/cats/effect/std/QueueSource.scala:53`, loop `:61-77`) calls `tryTake` in a loop with no mask. A cancel between two steps drops the accumulated elements.
- `UnboundedAsyncQueue` (`Queue.scala:871`) does not override `tryTakeN`. So `Queue.unbounded[IO]` uses the loop and loses elements. The CE-0121 reproducer prints this case (`reproducers/CE-0121/Repro.scala`).
- `BaseBoundedAsyncQueue#tryTakeN` (`Queue.scala:700-705`) is one `F.delay`. It is atomic and loses nothing.
- Track Q's Queue model (`CatsEffectInLean/Std/Queue*.lean`, wiki `queue-families-model.md`) does not mirror `tryTakeN` or `tryOfferN`. Its `noLoss` statements do not cover this case.
- Inventory rows `std.QueueSource.tryTakeN` and `std.Queue.BaseBoundedAsyncQueue.tryTakeN` are still `todo`.
- Open item: mirror `QueueSource.tryTakeN` and the `BaseBoundedAsyncQueue` override in the Queue model, add `tryTakeN` to the Queue harness scripts, and state `noLoss` with it. The expected result: refuted for `unbounded` (and the other kinds without an override, check each), held for `bounded(n)` with an `Async` `F`.

## Merge with track M (origin/main 37f176f)

- Both tracks had appended generator blocks in `difftest/py/gen.py` with name bases. Track M's MapRef block uses base 130000. Track D's pqueue block also used 130000. The merge moved pqueue to 140000 (dequeue stays at 120000).
- `fresh('q')` and `fresh('f')` do not draw from the RNG. So the change does not change which programs are generated, only the handle names.
- Track M did not add `difftest/cases/mapref.jsonl` to the fixed-case lists in `.github/workflows/ci.yml`. The merge did not add it either.
