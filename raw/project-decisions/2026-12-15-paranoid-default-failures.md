# Paranoid kernel check (default target) fails: nanoda memory (2026-12-15)

Source: orchestrator runs and GitHub Actions API (read only).

- Run `49373652540` (`paranoid.yml`, weekly, on `63f257e`, 2026-12-14): job "Independent kernels" ended `failure` after 67 min. Annotation: "The hosted runner lost communication with the server."
- Run `49405964684` (`paranoid.yml`, manual dispatch for review 23 C4, on `55fc368`, 2026-12-14): same job, same annotation, after 65 min. Step `lake check --paranoid` = cancelled.
- Last success: run `47833636291` on `968c2c2` (2026-12-07).
- Local run of `lake check --paranoid` on `e5e861c` (2026-12-15, orchestrator machine): 26.5 min, exit 1, `error: nanoda exited with 143`. Lean paranoid kernel, lean4lean, con-leche, con-ron and the default kernel accepted. Process memory sampled every 30 s: `nanoda_bin` grew to at least 27.4 GB RSS before it was stopped; `con-leche` peak about 11 GB. A GitHub hosted runner has about 16 GB.
- Conclusion: the runner failures are caused by nanoda memory use, not by a random runner fault. No kernel rejected a constant.
- Fix: track K (no kernel, constant, module, check or allowlist entry may be removed). Review 24 C4 needs `paranoid.yml` to pass once on a commit that contains `6ec2b33` after the fix, and `paranoid-heavy.yml` to run on such a commit.
