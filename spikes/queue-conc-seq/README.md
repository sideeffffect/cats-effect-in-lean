# Real-library check of `std.Queue.Concurrent.seqSpec` (Phase 8 track Q6)

Run: `scala-cli run QueueConcSeqCheck.scala`. For series/3.x, replace `:3.7.1` in the two
`using dep` lines by a local snapshot version (for example `3.7.1-89-de84c01`) in a copy.

The check runs the harness of `rootIO k [s] [] (.join [0])`: make the queue, start one fiber
with the script, join it, cancel it, drain with `tryTake`. Kinds: `boundedForConcurrent(1..3)`,
`unboundedForConcurrent`, `synchronous`, `droppingForConcurrent(1..2)`, `circularBuffer(1..2)`
(the file is in package `cats.effect.*` to reach the `private[effect]` factories). Scripts: all
1555 scripts of length 0..4 over `offer`, `tryOffer`, `take`, `tryTake`, `size`, `cede` (fresh
values): 13995 runs per schedule kind. Schedules: a FIFO executor, `TestControl` with 2 seeds,
and the default runtime (blocked = no result within 200 ms; 64 runs at a time).

Result (2026-12-15), the same on v3.7.1 and on `3.7.1-89-de84c01` (series/3.x `de84c01f76`):

```
FIFO: 13995/13995 meet the statement
TestControl (2 seeds): 27990/27990 meet the statement
default runtime: 13995/13995 meet the statement
CHECK OK concSeqSpec
```
