# Real-library check of `std.AtomicCell.seqSpec` (Phase 8 track P3)

Run: `scala-cli run AtomicCellSeqCheck.scala`. For series/3.x, replace `:3.7.1` in the two
`using dep` lines by a local snapshot version (for example `3.7.1-89-de84c01`) in a copy.

The check runs the harness of `seqProg k fac (.nat init) ops` (Props/Phase7/AtomicCell.lean): the
factory (`of(init)`, or `empty` with `M.empty = init`), then one fiber runs the script; each op
runs under `attempt` and records its answer; effects record a marker, cede `j` times, then succeed
or raise; at the end `get`. Scripts: all scripts of length 0..3 over 15 ops and of length 0..2
over all 25 ops of the domain (every operation, `+n` and raising functions, effects with
`j` in 0..2 that succeed or raise), for `k` in 0..1 (`AsyncImpl`, `ConcurrentImpl` through
`AtomicCell.concurrent`, as in difftest/Interp.scala), `fac` in 0..1 and `init` in {0, 5}:
32288 runs per schedule kind. Schedules: a FIFO executor, `TestControl` with 2 seeds, and the
default multi-threaded runtime (64 scripts at a time).

Result (2026-12-14), the same on v3.7.1 and on `3.7.1-89-de84c01` (series/3.x `de84c01f76`):

```
FIFO: 32288/32288 meet the statement
TestControl (2 seeds): 64576/64576 meet the statement
default runtime: 32288/32288 meet the statement
CHECK OK acSeqSpec
```
