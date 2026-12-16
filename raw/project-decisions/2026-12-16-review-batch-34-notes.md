# Review batch 34 notes (2026-12-16): Phase 8 batch 8.14 gate

Source: own work of the independent reviewer. Review file: `review/2026-12-16-review-batch-34.md`. Range `2a023c0..dfeefc7` (tracks Q9 and N9). Read only; no build, Lean, sbt, scala-cli or difftest run.

## Verdicts

- `std.Queue.twinSeq.ordinary` (proven, new): FAITHFUL. Only new hypothesis: `s.countP Op.adds ≤ intMax` (`offer`, `tryOffer`). Exact: a `BoundedQueue` adds only if `size < capacity` (`Queue.scala:405`, `:422`), and `intMax + 1` offers is the input of `twinSeq_false_model`. Other quantifiers of `twinSeq` kept. Closes review 33 N1.
- `std.Queue.Concurrent.seqSpec`, `std.Queue.Async.seqSpec` (proofs changed): stay FAITHFUL. `concSeqSpec_proven : concSeqSpec` and `asyncSeqSpec_proven : asyncSeqSpec` keep their types (`qq_seq (concQQ …)`, `qq_seq (asyncQQ …)`).
- `std.Hotswap.swapReturnsOwn` (refuted, CE-0149, new): FAITHFUL. Model `hswapIO` = `nes.swap(next.map(_.some)) *> get.use(_.get.pure[F])` (`Hotswap.scala:109-113`), two lock sections. Hypotheses (pure programs, no cancels, no late ops) are test shapes; the race needs none of the excluded cases.
- `std.Dequeue.zeroCapacityFifo` (CE-0148 update): stays FAITHFUL. Variant 71 adds only the check of `Queue.scala:441` to the `Dequeue.scala:208-212` case. Closes review 33 N3.

## Facts checked (Scala, `git show`)

- v3.7.1 `Queue.scala:101-103`, `:105-106`, `:405`, `:422`, `:437-446`, `:441`; `Queue.scala:484-496` (`tryTake` has no `size - 1 < capacity` check, so variant 71 correctly leaves `tryTakeMod` alone).
- v3.7.1 `Dequeue.scala:199-240` (`_take`), `:208-212`, `:252-266` (`_tryTake`, same shape as `Queue#tryTake`).
- v3.7.1 `Hotswap.scala:53` (deprecated), `:57-58` (Scaladoc "returns the newly allocated `R`"), `:97-99`, `:105-119`, `:109-113` (with the comment "this leaks the contents of the Resource … intentionally" at `:110-111`).
- v3.7.1 `NonEmptyHotswap.scala:121-129` (`swap`: own `F.uncancelable`, `exclusive.mapK(poll)`), `:172-178` (`getOpt`), `:180` (`clear`).
- v3.6.4 `Hotswap.scala:131-139`: `swap` under one exclusive section, `.as(r)` at `:136`.
- Registry recount: 131 entries, 10 proven, 28 refuted, 93 open (`Registry.lean` 111: 2/21/88; `RegistryHeavy.lean` 20: 8/7/5).
- Inventory (CSV diff): 3255 rows, status counts unchanged (1863 excluded, 1305 todo, 87 modelled); 28 rows list a new entry (22 Queue, 6 Hotswap).
- CI (`gh run list`): CI `49752443708` on `dfeefc7` pending; runs on `0347a04`, `2a023c0`, `ba40aa5` cancelled; paranoid-heavy `49726404850` on `277680e` in progress. Review 33 C1 and C2 not met yet.

## Gate

Batch 8.14: PASS on C1 (CI green on `dfeefc7` or later with the heavy audit of the Q9, N9 modules, the changed Q6/Q7/Q8 modules and the review 33 modules) and C2 (both paranoid workflows on a commit with `dfeefc7`; the three QUESTIONS.md Q7 pairs do not block if they are the only red jobs and every new or changed module is green on all six kernels).

## Notes for the next batch

- N1: the bound of `twinSeqOrdinary` is needed only for the unbounded pair; the bounded and dropping twins agree on every script in the model, and no row says so.
- N2: the CE-0149 `possible_fix` sketch makes the lock wait uncancelable (nested `uncancelable`: the inner `poll` of `nes.swap` only undoes its own mask). Correct the text; a cell variant (`next.evalTap(r => cell.set(r.some))`) keeps the cancel behaviour.
- N3: no fixed twin (v3.6.4 `swap`) for CE-0149 in the model; optional.
- N5: finalizer throw-vs-raise candidate carried a second time; give it a track or a decision.

## Lessons

- A strict reading of a trace (decode every value, give non-event values a tag that no spec event has) turns "same events" into "same trace" with an injectivity lemma. When every write of the trace already goes through one lemma, the change is a rename.
- A nested `F.uncancelable` does not give the inner `poll` back to the caller: under an outer mask, the inner `poll` is a no-op. A fix sketch that wraps a method with its own `uncancelable` in another one can remove a cancel point.
- A refutation of a weak statement is still valid (a stronger promise is broken too). Weakness of the conclusion matters only when the row is proven.
