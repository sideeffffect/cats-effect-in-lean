# Track D notes 2: CE-0121, smoke test, run limits (2026-12-14)

Own findings, Phase 7 batch 7.4, track D. Cats Effect v3.7.1 (eb0cc258).

## CE-0121: a canceled tryTakeN loses elements

- Found by `lake exe dqsmoke 200 10 s` (s = 1, 2, 3): 24 `noLoss` failures in 3 x 6000 runs, every one in a script with `tryTake*N` and a cancel plan. Other smoke failures (16, seed 1) were `fifo` checked on `pq` targets: a smoke bug (`dqFifo` is for `DqKind` only), fixed.
- Trace (`pq 2`): `tryOffered(0, true)` and nothing else; 0 is neither recorded as removed nor drained.
- Source: `Dequeue.scala:359-377` (`_tryTakeN`), `QueueSource.scala:61-77`, `PQueue.scala:233-234`: `tryTake flatMap { case Some(a) => loop(i + 1, limit, a :: acc) ... }`, no mask.
- Ruled out first: the recursive `poll(take)` after a wakeup. `IOFiber.scala:1258-1260` (`uncancelableSuccessK`) only decrements `masks`; the cancel check is at the top of `runLoop` (`IOFiber.scala:242`). `take` keeps elements in the queue and signals takers with `()` (`Dequeue.scala:159-161`).
- Twin: `BoundedAsyncQueue#tryTakeN` = one `F.delay` (`Queue.scala:700-705`). `Queue.bounded` picks it only for `1 < capacity < 65534` and `Async` F (`Queue.scala:74-90`). `UnboundedAsyncQueue` (`:871`) has no override, so `Queue.unbounded[IO]` uses the loop.
- Reproducer pitfall: the first version used N = 200000. Then `Queue.bounded(N)` is the Ref-based `BoundedQueue` (capacity above the Async cap), which also loses elements, so the "twin" seemed to fail. With N = 60000 the twin loses 0 of 20 trials. A baseline without cancel (N - got - size = 0) checks the measure.
- Lean witness search: the FIFO schedule (no choices) gives no loss for any cede count 0..59. A random search with 30 % preemption found one at once; greedy shrinking gave plan [(0, 0)], choices 5 x pick 0, preempt, 21 x pick 0, preempt (the same for dq 10, dqU, pq 10, pqU).
- Duplicates (gh, read-only, 2026-12-14): none. Related: #2920 (rule for take), #2917, #2918, #2999, #3003.
- Statements: `dqNoLoss`, `pqNoLoss` refuted; restated without `tryTake*N` as `dqNoLossNoTakeN`, `pqNoLossNoTakeN` (open; smoke 0 failures).

## Run limits

- A background command stops at its time limit (at most 2 h). The four first difftest runs (42000 and 14000 x 3 cases) were killed after 2 h. `opcount.py` prints the per-op table only at the end, so their counts were lost.
- Speed with 4 own and 4 other-track difftest processes on the machine: about 20000 cases per 3500-4000 s per process (0.18-0.2 s per case, `--max-size 10`). One run must stay at or below about 22500 cases.
- A wait loop for free memory (available >= 25 GB) also counts against the limit: the first one waited 1 h and was killed.

## Other

- `DequeueWitness` needed `set_option maxHeartbeats 0` (the elaborator hit 200000 heartbeats at `dqSeq_sat`, four `decide +kernel` runs of `dqAllScript`). After that: 259 s, 3.7 GB. Batteries A, B, C: 357 s, 490 s, 328 s, at most 3.5 GB.
- `tools/DqSmoke/Main.lean`: a `let mut` variable cannot be shadowed by a `let` of the same name in a `do` block (error "mutable variable `scripts` cannot be shadowed").
