# Real-library check of `std.Queue.Synchronous.tryHandoff` (Phase 8 track P)

Run: `scala-cli run HandoffCheck.scala`. For series/3.x, replace `:3.7.1` in the two `using dep`
lines by a local snapshot version (for example `3.7.1-89-de84c01`) in a copy.

Result (2026-12-14), the same on v3.7.1 and on `3.7.1-89-de84c01`:

```
FIFO A: 225/225 meet the statement
FIFO B: 225/225 meet the statement
extra x = null: A true, B true
random seeds (not covered by the statement): A 998/2000, B 998/2000 hand over
CHECK OK syncHandoff
```
