# Real-library check of `std.Queue.Async.seqSpec` (Phase 8 track Q7)

Run: `scala-cli run QueueAsyncSeqCheck.scala`. For series/3.x, replace `:3.7.1` in the two
`using dep` lines by a local snapshot version (for example `3.7.1-89-de84c01`) in a copy.

Copy of `spikes/queue-conc-seq` with the `Async` kinds of `AsyncAny`: `bounded(2..4)` and
`bounded(65533)` (`BoundedAsyncQueue`), `dropping(2..3)` (`DroppingAsyncQueue`), `unbounded`
(`UnboundedAsyncQueue`). The check prints the runtime class of each kind first. Same harness
(`rootIO k [s] [] (.join [0])`), same 1555 scripts (length 0..4 over `offer`, `tryOffer`,
`take`, `tryTake`, `size`, `cede`): 10885 runs per schedule kind.

Result (2026-12-16), the same on v3.7.1 and on `3.7.1-89-de84c01` (series/3.x `de84c01f76`):

```
FIFO: 10885/10885 meet the statement
TestControl (2 seeds): 21770/21770 meet the statement
default runtime: 10885/10885 meet the statement
CHECK OK asyncSeqSpec
```
