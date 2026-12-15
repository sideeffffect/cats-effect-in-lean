# Track T1 gate check (decision 94), 2026-12-15

Source: independent read-only review of `git diff d122838 a4f932a` (track T1, self-test speed).

- Verdict: PASS. No check removed, skipped or made conditional; no threshold, sample size, seed or the 60 s limit changed (`selftest.py:265-266`).
- Parallel runs: separate temp files per run (`drive.py:107`); worker errors re-raise through `fut.result()` (`drive.py:124-125`).
- `ops_of` gives the same op counts as the old per-op `_has_op` walk, nested programs included.
- `DIFFTEST_JAVA_OPTS=-XX:TieredStopAtLevel=1` is set only in the self-test process; CI difftest and 50,000-case steps do not see it. `-XX:hashCode=2` stays.
- Determinism check: two separate JVMs, same input; running them at the same time is not weaker.
- Residual risk: wall-clock hang timeout (`base_timeout=60`) under C1-only JIT and parallel load on a slow runner can give a false "hang"; that fails the run loudly, it cannot hide a mismatch.
- Nits: mock command string written twice (`selftest.py:217`, `:230`); `ci.yml` comment "About 15 s" (fixed by the orchestrator: "About 30 s (limit 60 s)").
