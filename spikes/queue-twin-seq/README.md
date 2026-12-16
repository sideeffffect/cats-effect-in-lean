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

## Ordinary scripts (Phase 8 track Q9)

Run: `scala-cli run QueueTwinSeqOrdinaryCheck.scala`. Statement `std.Queue.twinSeq.ordinary`
(`twinSeqOrdinary`: at most `intMax` adds). Same pairs and schedules; scripts: the 1555 scripts of
length 0..4, 3000 random scripts of length 5..12 (seed 99), 40 offer-heavy scripts of 10..2000 ops
(41355 pairs). A pair that differs on the default runtime at 200 ms is run again, alone, with a 5 s
timeout (a 200 ms timeout alone cut slow runs under CPU load: 94 false differences).

Result (2026-12-16):

```
v3.7.1:
FIFO: 41355/41355 pairs agree
TestControl (3 seeds, result sets): 41355/41355 pairs agree
default runtime: 41355/41355 pairs agree (79 pairs run again with a 5 s timeout)
CHECK OK twinSeqOrdinary
series/3.x 3.7.1-89-de84c01 (de84c01f76, in a copy with the two `using dep` lines changed):
FIFO: 41355/41355 pairs agree
TestControl (3 seeds, result sets): 41355/41355 pairs agree
default runtime: 41355/41355 pairs agree (57 pairs run again with a 5 s timeout)
CHECK OK twinSeqOrdinary
```

## Finite-capacity pairs, no bound on adds (Phase 8 track Q10)

Run: `scala-cli run QueueTwinSeqFiniteCheck.scala`. Statement `std.Queue.twinSeq.finite`
(`twinSeqFinite`: the bounded and the dropping pair, every script). Pairs: caps 2, 3, 4, 7, 100,
65533 (no unbounded pair). Scripts: the 1555 scripts of length 0..4, 3000 random scripts of length
5..12 (seed 101), 40 offer-heavy scripts of 10..2000 ops, 4 random scripts of 200000 ops (about
100000 adds each), 2 alternating scripts with 100000 adds (each add followed by a take or tryTake):
55212 pairs. Default-runtime timeout: 200 ms, 20 s for the long scripts. Scripts of 1000000 ops ran
out of heap in `TestControl`.

Result (2026-12-16):

```
v3.7.1:
FIFO: 55212/55212 pairs agree
TestControl (3 seeds, result sets): 55212/55212 pairs agree
default runtime: 55212/55212 pairs agree (0 pairs run again with a longer timeout)
CHECK OK twinSeqFinite
series/3.x 3.7.1-89-de84c01 (in a copy with the two `using dep` lines changed): the same four lines.
```
