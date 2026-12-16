# Real-library check of `std.Queue.twinSeq` (Phase 8 track Q8)

Run: `scala-cli run QueueTwinSeqCheck.scala`. For series/3.x, replace `:3.7.1` in the two
`using dep` lines by a local snapshot version (for example `3.7.1-89-de84c01`) in a copy.

The check runs the harness of statement 6 (`rootIO k [s] [] (.join [0])`: one child fiber runs
the script, the root joins it, then drains) on both sides of each twin pair and compares the
results (summary and trace):

- `boundedForConcurrent(cap)` vs `bounded(cap)` and `droppingForConcurrent(cap)` vs
  `dropping(cap)`, for cap 2, 3, 4, 65533;
- `unboundedForConcurrent` vs `unbounded`.

Scripts: all 1555 scripts of length 0..4 over `offer`, `tryOffer`, `take`, `tryTake`, `size`,
`cede` (13995 pairs per schedule kind). Schedules: a FIFO executor, `TestControl` with 3 seeds
(sets of results), the default runtime (timeout 200 ms marks a blocked run). The check prints the
runtime class of each side first.

Result (2026-12-16), the same on v3.7.1 and on `3.7.1-89-de84c01` (series/3.x `de84c01f76`):

```
FIFO: 13995/13995 pairs agree
unbounded: BoundedQueue vs UnboundedAsyncQueue
TestControl (3 seeds, result sets): 13995/13995 pairs agree
default runtime: 13995/13995 pairs agree
CHECK OK twinSeq
```

The check cannot reach the difference of the unbounded pair: `unboundedForConcurrent` is
`BoundedQueue` with capacity `Int.MaxValue` (`Queue.scala:101-103`), so it blocks only after
2^31 - 1 elements (about 48 GB of queue cells). In the Lean model this difference refutes
statement 6 (`QueueTwinSeq.twinSeq_false_model`).
