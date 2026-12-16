# 2026-12-16: run.sh class-path lock (fix of a T1 race)

Source: orchestrator finding. CI run 49663838712 on commit 176930a.

## Fact

- The CI job "Difftest runner (Scala)" failed in the step "Difftest generator and driver self-test".
- Error: `run.sh failed (exit 1): [info] waiting for lock on /home/runner/.sbt/boot/sbt.boot.lock to be available`, then `run.sh: could not read the class path from sbt`.
- Track Q6 saw the same error once on a local first run of `selftest.py` (the rerun passed).

## Cause

- Track T1 starts several `run.sh` processes at the same time (`drive.run_both`, and the self-test runs its two Scala determinism runs and the mock run together).
- On a new checkout, `difftest/target/classpath.txt` does not exist. Each `run.sh` then starts sbt to export the class path.
- Concurrent sbt starts compete for the sbt boot lock. One of them gives no class path line, and `run.sh` stops.

## Fix

- `run.sh` takes an exclusive `flock` on `difftest/target/classpath.lock` before it builds the class path. It checks again inside the lock. Only one process runs sbt; the others wait and then read the new file.
- No check, case, threshold, sample size or time limit changed. The path where the class path file is current does not take the lock.

## Test

- Remove `difftest/target/classpath.txt`, start 3 `run.sh` at the same time on 3 cases: all 3 exit 0 with 3 output lines each.
- Full pre-push chain passes (see the commit).
