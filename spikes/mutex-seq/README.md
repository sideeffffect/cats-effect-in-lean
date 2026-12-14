# Real-library check of `std.Mutex.lock.seqSpec` (Phase 8 track P2)

Run: `scala-cli run MutexSeqCheck.scala`. For series/3.x, replace `:3.7.1` in the two `using dep`
lines by a local snapshot version (for example `3.7.1-89-de84c01`) in a copy.

The check runs all 511 scripts of length 0..8 over `lock` / `lockNested` (the harness of
`mutexSeqRoot`) under three kinds of schedule: a FIFO executor, `TestControl` with 4 seeds, and
the default multi-threaded runtime (blocked = no result within 200 ms).

Result (2026-12-14), the same on v3.7.1 and on `3.7.1-89-de84c01` (series/3.x `de84c01f76`):

```
FIFO: 511/511 meet the statement
TestControl (4 seeds): 2044/2044 meet the statement
default runtime: 511/511 meet the statement
CHECK OK mutexSeqSpec
```
