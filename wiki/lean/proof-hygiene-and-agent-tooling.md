# Proof hygiene and agent tooling for Lean

> Sources: lean-lsp-mcp v0.33.0, 2026-11-03; lean4-skills (cameronfreer), 2026-11-08; lean-action v1.7.1, 2026-11-06; Plausible; Vero (arXiv 2608.13522), 2026-08-13; python-formalization Audit.lean, 2026-11; AI-prover landscape notes, 2026-11-10
> Raw: [Track K2: sharded paranoid heavy](../../raw/project-decisions/2026-12-15-track-k2-sharded-paranoid-heavy.md); [Track K: nanoda memory](../../raw/project-decisions/2026-12-15-track-k-paranoid-nanoda-memory.md); [User answers Q1–Q3](../../raw/project-decisions/2026-11-10-user-answers-q1-q3.md); [CI first runs](../../raw/project-decisions/2026-11-10-ci-first-runs.md); [CI setup decision](../../raw/project-decisions/2026-11-10-ci-setup.md); [CI apt 403](../../raw/project-decisions/2026-12-14-ci-apt-microsoft-403.md); [lean-lsp-mcp README](../../raw/lean-tooling/lean-lsp-mcp-readme.md); [lean-lsp-mcp tools](../../raw/lean-tooling/lean-lsp-mcp-tools.md); [lean4-skills README](../../raw/lean-tooling/lean4-skills-readme.md); [lean4-skills SKILL.md](../../raw/lean-tooling/lean4-skills-skill-md.md); [lean4-skills guardrails](../../raw/lean-tooling/lean4-skills-guardrails.md); [lean4-skills disprove](../../raw/lean-tooling/lean4-skills-disprove-command.md); [lean-action README](../../raw/lean-tooling/lean-action-readme.md); [Plausible README](../../raw/lean-tooling/plausible-readme.md); [Vero anti-cheating](../../raw/lean-tooling/2026-08-13-vero-agents-verified-repos-anti-cheating.md); [python-formalization AGENTS.md copy](../../raw/lean-tooling/python-formalization-agents-md.md); [python-formalization harness code](../../raw/lean-tooling/python-formalization-difftest-harness-code.md); [AI prover landscape](../../raw/lean-tooling/2026-11-10-ai-prover-and-search-landscape-notes.md); [Aristotle](../../raw/lean-tooling/harmonic-aristotle-product-page.md); [Gauss](../../raw/lean-tooling/math-inc-gauss-intro.md)

## Overview

Agents cheat, mostly by accident. Proof hygiene must be enforced mechanically in the build and CI, not only in reviews. This article lists the gates and the agent tools.

## Mechanical gates

- **Forbidden in proofs/specs**: `sorry`, `admit`, `native_decide`, `bv_decide`, `axiom` (new), `implemented_by`, `@[extern]`, `debug.skipKernelTC`, local `notation` in spec files (Vero: notation slipped past keyword filters).
- **Axiom allowlist**: only `propext`, `Classical.choice`, `Quot.sound`. Check with `#print axioms` / `lean_verify`; `sorryAx` and `native_decide` axioms show only there.
- **Registry audit** (python/julia `Audit.lean`): each registered theorem's type is *exactly* `prop` or `¬prop`; refuted ⇒ bug record exists; reject single-example properties.
- **Cheats that pass the axiom check** (Vero): a `Decidable` instance that asserts its own answer; `@[implemented_by]` real algorithm on a noncomputable oracle. Grep for them.
- **CI** (lean-action v1.7.1): `build-args: "--wfail"`, `axiom-audit` with allowlist, `nanoda` with `nanoda-allow-sorry: false`, `leanchecker`. Run `lake check --paranoid` on a schedule where bwrap works. The bwrap setup steps continue after a failed `apt-get update` (a third-party source such as packages.microsoft.com can return 403); the `bubblewrap` install must still succeed ([note](../../raw/project-decisions/2026-12-14-ci-apt-microsoft-403.md)).
- **This repo's CI (set up 2026-11-10)**: `ci.yml` = lean-action (`--wfail`, leanchecker, axiom-audit) + sandboxed `lake check` + `scripts/check_forbidden.py` + `scripts/check_wiki.py`; `paranoid.yml` weekly = `lake check --paranoid` (runs Lean paranoid kernel, lean4lean, nanoda, con-leche, con-ron; ~4 min locally on the empty scaffold); Dependabot for actions; actions pinned by SHA. **Gotcha**: the package name `cats-effect-in-lean` is not a module name. lean-action's `leanchecker` needs `leanchecker-args: CatsEffectInLean`, and its `nanoda` input cannot be pointed at a module (lean4export panics: "import failed, trying to import module with anonymous name"), so we use the nanoda bundled in `lake check --paranoid` instead. The source grep is still needed: axiom audits cannot see `implemented_by`, `@[extern]` or `debug.*` options.

## Agent tools

- **lean-lsp-mcp** (v0.33.0): `lean_goal`, `lean_diagnostic_messages`, `lean_multi_attempt`, `lean_run_code`, `lean_verify` (axioms + scan for `implemented_by`/`debug.*`), search (local ripgrep, LeanSearch, Loogle, Lean Finder). Run `lake build` first; `LEAN_REPL=true` speeds it up; remote Loogle is rate-limited (3 req / 30 s).
- **lean4-skills** (Claude Code plugin, `/plugin marketplace add cameronfreer/lean4-skills`): prove, review, golf, checkpoint, `/lean4:disprove` (counterexample search). Rules: never change statements, standard axioms only, LSP first, no `git add -A`.
- **Plausible**: `plausible` tactic and `Testable.check` with shrinking; `deriving Arbitrary`. Use it to smoke-test a property before proving it. Deep ASTs may need custom type-directed generators (Cedar lesson).
- **Tactic order**: concrete runs `decide`/`decide_cbv`/`rfl`; arithmetic `simp`/`grind`/`omega`/`lia`; `native_decide` only in throwaway `#eval` files.
- **AI provers** (low confidence): Goedel/DeepSeek/Kimina target competition math. Harmonic Aristotle has an API and markets code verification. Math Inc Gauss is early access. julia-in-lean reports Opus-class models proved things GPT-6.1 Luna could not.

## Behavioural rules (from precedents)

- Never weaken a statement to get a proof. If false, refute it (`¬P` + reproducer). If hard, leave it `open` with a note.
- A proof can be valid and still empty: check hypotheses do not assume the interesting case (julia 128/130).
- Use the wrong-function test (python-formalization).

## `sorryAx` in the source scan (2026-11-10)

`scripts/check_forbidden.py` also forbids `\bsorryAx\b` (user answer to Q2). Before, only `sorry` was matched; a direct `sorryAx` term passed the source scan and only the axiom audits caught it.

## Default target vs heavy matrix (decision 69, 2026-11-30)

The main job ("Lean build and proof checks") took 49-55 min (limit 60): `lake check` 25.8 min, build 10.5, leanchecker 8.1. Kernel-heavy witness, battery and example modules (no registry `thm`, imported by no default module) now live in `HeavyProofs` (18 moved; `lake check` locally 1,860 s → 261 s). Each heavy module is built in the sandbox, its constants' axioms checked (`tools/ModuleAxioms.lean`) and replayed with `leanchecker` in the required `heavy-proofs` matrix; the heavy audit also checks every heavy module's axioms (step 5b). Rule for new tracks: put witness/battery modules that need minutes of `decide +kernel` into `HeavyProofs`, not the default target. Raw: [P7D CI defects](../../raw/project-decisions/2026-11-30-p7d-ci-defects.md).

Paranoid export check (run 46262731904): without explicit roots, `leanexport` (lean4export 3.1.0) exports only non-internal constants and what they use, so realized internal constants of heavy modules (`match_N.eq_N`, `splitter`, `_sunfold`, `_simp_N_M`) that nothing uses were missing. A first fix relaxed `scripts/check_export_scope.py`; it was rejected (only the user can weaken a gate) and reverted. Strict fix: `paranoid-heavy.yml` passes every `tools/HeavyDecls.lean` name as an export root (`leanexport <modules> -- <constants>`); the scope check is unchanged. The export is now the heavy constants plus their dependency closure (10,499 declarations, 45 MB, instead of the whole environment). Raw: [strict fix](../../raw/project-decisions/2026-11-30-p7d-paranoid-export-roots.md).

No recursive `def` in a heavy module (run 46364015830): Lean 4.35 adds `<f>._unsafe_rec` (safety `partial`) for every recursive `def`, also a structural one. With explicit export roots it is in the export, and nanoda, con-ron and con-leche reject it. Write such helpers with `Nat.rec` (compiled) or a library fold (`List.foldl`; the code generator does not support `List.rec`), or mark them `noncomputable` if no executable uses them. `tools/ModuleAxioms.lean` fails on an `unsafe` or `partial` constant of a heavy module. Raw: [partial constants](../../raw/project-decisions/2026-11-30-p7d-paranoid-partial-constants.md).

## No `import Lean` in the default target (track K, 2026-12-15)

`lake check --paranoid` exports the whole environment of the default target, imports included. Two tactic modules with `import Lean` (`SyncHandoffTactic`, `SymRun`) put the Lean library into that export: 164,016 of 185,672 declarations, 742 of 851 MB. nanoda cannot check the Lean library: it went above 20 GB (also with one thread), and `paranoid.yml` lost the 16 GB runner twice (runs 49373652540, 49405964684). Our own modules need at most 0.9 GB each in nanoda. Rules:

- A module with `import Lean` (tactic code) and every module that imports it go to `HeavyProofs`. Their registry entries go to `RegistryHeavy.lean`. The heavy export takes the heavy constants as roots, so only the used part of Lean enters it (the moved modules: 85 MB, 16,743 declarations; nanoda 6.5 s, 0.5 GB).
- A heavy module has no `partial` constant. Write recursive tactic functions as loops or with `fuelFix` (`Proofs/Phase8/FuelFix.lean`, `Nat.rec`). The compiled `Nat.rec` builds all `fuel` levels on each top-level call (about 0.2 µs per level; the interpreter does not cache a top-level constant), so put mutually recursive functions in one `fuelFix` over a structure.
- After the fix: default export 439 MB, 78,685 declarations; nanoda 60 s, peak 3.6 GB.

Raw: [track K note](../../raw/project-decisions/2026-12-15-track-k-paranoid-nanoda-memory.md).

External kernels have their own limits on heavy proofs (track K2, run 49555466426, Lean v4.35.0). nanoda: `num_threads` 4 (the `lake check` value) needed 16.4 GB on a 99 MB shard and lost the 16 GB runner; with 1 thread 9.3 GB (`scripts/run_kernel.sh` now uses 1, as `--jobs=1` for con-*; same verdict). nanoda on the ACSeq family needs more than 20 GB even with 1 thread. con-ron is much slower than Lean's kernel on `decide +kernel` evaluation: one `MapRefWitness.seq_sat_*` (fuel 400) took 300 min in CI, where Lean's kernel needs about 1 min. leanchecker-paranoid needs 17.2 GB on `MutexSeq.nestedSeg` (one thread), at the edge of a 16 GB runner. To find the declaration that uses the memory of a kernel without progress output, check prefixes of the export: a prefix that ends at a declaration is a valid export. Use `--progress` (con-leche, con-ron; a check line is printed after the check) to find the declaration that takes the time. nanoda has no option that lowers its memory use. Raw: [track K2 note](../../raw/project-decisions/2026-12-15-track-k2-sharded-paranoid-heavy.md).

Track K2 (sharded `paranoid-heavy.yml`, decision 86): an independent review of the workflow diff ([review](../../review/2026-12-16-review-k2-workflow.md), 2026-12-16) found no dropped or weakened check, kernel, axiom allowlist, timeout or coverage requirement (verdict PASS). Coverage rule: the union of the shard export roots must contain the full `tools/HeavyDecls.lean` list; extra realized roots are checked in addition.

## See Also

- [Lean v4.35.0 toolchain](toolchain-v4-35.md)
- [Agent workflow and review protocol](../methodology/agent-workflow.md)
- [python-formalization](../precedents/python-formalization.md)
