# Real-library check of `std.Semaphore.seqSpec` (Phase 8 track P2)

Run: `scala-cli run SemSeqCheck.scala`. For series/3.x, replace `:3.7.1` in the two `using dep`
lines by a local snapshot version (for example `3.7.1-89-de84c01`) in a copy.

The check runs all scripts of length 0..3 over the 12 ops `acquireN(n)`, `releaseN(n)`,
`tryAcquireN(n)` (n in 0..2), `available`, `count`, `permit.use(_ => available)` (the harness of
`semSeqRoot`), for k in 0..2: 5655 runs per schedule kind. Schedules: a FIFO executor,
`TestControl` with 2 seeds, and the default multi-threaded runtime (blocked = no result within
200 ms; 64 scripts at a time).

Result (2026-12-14), the same on v3.7.1 and on `3.7.1-89-de84c01` (series/3.x `de84c01f76`):

```
FIFO: 5655/5655 meet the statement
TestControl (2 seeds): 11310/11310 meet the statement
default runtime: 5655/5655 meet the statement
CHECK OK semSeqSpec
```
