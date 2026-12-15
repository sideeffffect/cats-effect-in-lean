# Track T1 notes (2026-12-15): faster difftest self-test

Source: own work (decision 93, track T1). Problem: `difftest/py/selftest.py` took 60.2 s in CI run 49606616004 (commit `7fce046`) and failed its `dt < 60` check. Earlier CI runs: 42.6–54.8 s.

## Rule

No check, threshold, sample size, seed or coverage check changed. The 60 s limit stays. Only the code paths got faster.

## Profile (cProfile, before, 16 CPUs, load about 8: 53.8 s)

- 37 s of 54 s: waiting on 30 subprocess runs (`subprocess` `poll`). Each Scala JVM run costs about 0.5 s start-up plus about 1 s for 800 cases.
- 28 s: `drive.shrink` of the largest mock mismatch. 9 rounds; each round ran the Scala batch, then the mock Lean batch (`mock_lean.py` runs the Scala runner again), one after the other. 3.9 s of it is Python (`case_candidates`: `well_typed`, `dumps`).
- 8.9 s: `coverage.run` (600 cases, then 6,322 prefix runs; two dependent JVM runs).
- 5.2 s: static op coverage of section 2: `drive._has_op` walked each of the 400 programs once per op (about 45 ops, 18,000 walks).
- 2.3 s: `gen.gen_cases` (3 calls). 3.8 s: `typecheck` (golden cases and shrink candidates).
- A JVM run of 400 cases uses about 5 s of CPU for 1.5 s of wall time (C2 JIT threads). On a 4-CPU runner (CI `ubuntu-26.04`), parallel runs compete for CPU.

## Changes

1. `drive.run_both(cases, lean_cmd)`: the Scala and Lean runs of one batch at the same time (a thread). Used by `shrink` (each round) and `drive.py corpus --lean`. Both are separate processes, so the results do not change.
2. `selftest.py` section 3–5: the two Scala determinism runs and the mock Lean run of the same 800 cases run at the same time (they are independent). The check lines print in the same order.
3. `selftest.py` section 2: the op names of each case are computed once (`drive.ops_of`), and each coverage count is `op in ops`. `op in ops_of(p)` iff `_has_op(p, (op,))` (both look for a dict with `'op' == op` anywhere; op names are strings). Same counts (hash below).
4. `run.sh` reads `DIFFTEST_JAVA_OPTS` (extra JVM options, empty by default). `selftest.py` sets it to `-XX:TieredStopAtLevel=1` (C1 JIT only) unless it is set. Short runs need about a third of the CPU time (800 cases: 6.4 s to 2.2 s CPU). A JIT level does not change program behaviour; the identity hash stays `hashCode=2` (decision 67; compare the `ActiveProcessorCount` flag of track P7D, which did change an order). Evidence: byte-identical runner output for the 800 self-test cases, the 600 coverage cases and the 6,322 prefix runs, default vs C1. Long runs (`drive.py run`, `scala-check`) keep the default JIT.
5. A dynamic CDS archive (`-XX:SharedArchiveFile`) did not help (start-up 0.52 s to 0.63 s); not used.

## Evidence: same inputs

Script hashes (sha256, first 16 hex) of `gen.gen_cases(20261110, 400)` + the 400 testcontrol variants, `gen.gen_cases(20261110, 600, max_size=40)`, the static op counts, the mock bins and the shrunk case. Before (HEAD `d122838`) and after (also with C1): all equal.

- self-test cases: `4ca4fb080627e0ae`; coverage cases: `fe3391667ff0b509`; static op counts: `b4fc48faa8403ba4` (old `_has_op` and new `ops_of` code)
- bins `{'agree': 705, 'mismatch': 47, 'unsupported': 37, 'known-model-bug': 1, 'inconclusive': 10}`
- shrunk case `650b7642e25c0dc5`: `g20261110-375`, `onCancel(canceled, cede)`
- `gen.py` unchanged. All 31 check lines print the same text (only the time differs), in 3 of 3 paired runs.

## Timings (same machine, 16 CPUs, other load 5.7–7.9; `systemd-run -p AllowedCPUs=0-3`, as the 4-CPU CI runner)

| run | before | after |
|-----|--------|-------|
| 1 | 43.9 s | 29.6 s |
| 2 | 42.4 s | 27.2 s |
| 3 | 44.3 s | 27.0 s |
| 2 CPUs | 41.7 s | 27.3 s |

Unrestricted (16 CPUs, load 8): 53.8 s before, 40.8 s after changes 1–3 (profiled).
