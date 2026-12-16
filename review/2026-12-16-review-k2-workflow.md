# Review: track K2 workflow change (2026-12-16): sharded `paranoid-heavy.yml`

Reviewer: independent agent. It did not write the code.
Reviewed: branch `track-k2`, head `2cba0a47f2fc639cb78d9b438a2022235e834840`, against `origin/main` `98d354c` (`git diff origin/main...track-k2`).
Mandate: decisions 90, 92, 94, 96 and 98. Check that no check, kernel, threshold, time or memory bound, sample size or coverage requirement is dropped or weakened. Only the user may weaken a CI gate.
Method: read the diff of `.github/workflows/paranoid-heavy.yml`, `.github/workflows/ci.yml`, `scripts/heavy_shards.py`, `scripts/heavy_weights.json`, `scripts/export_heavy_shards.sh`, `scripts/run_kernel.sh`, and the unchanged scripts they call. Also ran `heavy_shards.py ids/plan/check` in a scratch checkout of `track-k2` (no CI, no push), with synthetic shard files to test the failure paths.
Line numbers below are at `track-k2`.

## Verdict: PASS

No check, kernel, axiom allowlist, timeout or coverage requirement is dropped or weakened. OK to merge.
Blocking items: none.

## Unchanged files (confirmed with `git diff --stat origin/main...track-k2`)

`scripts/check_export_scope.py`, `scripts/check_heavy_proofs.sh`, `scripts/check_heavy_module.sh`, `scripts/install_artifacts.sh`, `scripts/heavy_closure.py`, `scripts/sandbox.sh`, `tools/`, `scripts/check_forbidden.py`, `scripts/check_wiki.py`: no change.

## Answers

### 1. Every heavy module and every HeavyDecls constant still checked by every kernel? — Yes

- Kernel list: `paranoid-heavy.yml:123` still has all six kernels (`default, lean-paranoid, lean4lean, nanoda, con-leche, con-ron`), same as origin/main. The matrix is now `shard × kernel` (`paranoid-heavy.yml:122-123`), so each kernel runs on each shard. No `exclude:` entry.
- Modules: `heavy_shards.py:64-70` derives the heavy list from the lakefile roots (`heavy_closure.lakefile_roots`, closure minus the default target), the same source as `check_heavy_proofs.sh`. `plan` fails unless the union of the shards equals that list (`heavy_shards.py:109-112`) and no shard is empty (`:113-115`). A new heavy module enters the closure automatically. A module without a weight gets `DEFAULT_WEIGHT` (`:60, :95`); weights change only the balance.
- Constants: each shard export takes `HeavyDecls` of its modules as roots, and `check_export_scope.py` (unchanged) checks each export declares every root (`export_heavy_shards.sh:36-42`). Then `heavy_shards.py check` (`:124-168`) checks: ids = planned ids (`:131`), shard files = planned ids (`:133-135`), full module list = plan (`:142`), each shard's module file = plan (`:149`), non-empty roots (`:151`), union of modules = full list (`:156`), union of roots ⊇ full `HeavyDecls` list (`:159-161`).
- Fails loudly: yes. `plan` runs on every push in `ci.yml:248` and on each paranoid run in `heavy-plan` (`ids` re-runs `plan`, `paranoid-heavy.yml:46`). An `ISOLATED` root that is not a lakefile root is an error (`heavy_shards.py:99-101`). Local test at `track-k2`: `ids` = `[0..6]`, 7 shards, 208 modules. Synthetic `check` runs: correct input → rc 0; one extra constant in the full list → rc 1; ids `[0..5]` → rc 1; missing `shard-6.modules` → rc 1; empty `shard-3.decls` → rc 1; module list off by one → rc 1.
- Kernel job guard: a missing or empty shard export fails the job (`paranoid-heavy.yml:141`).

### 2. "Roots ⊇ HeavyDecls" instead of equality: sound? — Yes

The check is a name-set inclusion (`heavy_shards.py:159-161`): every name of the full list must be a root of some shard, else FAIL. Names are unique in an environment, and every shard export is built from the same `.olean` files. `check_export_scope.py` then confirms that the shard export declares each of its roots. So every heavy constant is declared in at least one shard export, and all six kernels check that export. Extra roots (realized constants such as `ofId?.eq_1` that a heavy module owns only in the shard import) are checked in addition and printed (`:166-167`). A constant can only be hidden if it is missing from the full list itself, which is the same `tools/HeavyDecls.lean` computation as on origin/main. Also, origin/main's scope check was already inclusion (`check_export_scope.py` export ⊇ roots), not equality.

### 3. Final aggregate fails if any job fails, is skipped or cancelled? — Yes

`paranoid-heavy` (`paranoid-heavy.yml:144-161`): `if: always()`, `needs` all four jobs, and `test ... = success` for plan, export and kernel. `heavy-module` must be `success`, or `skipped` only when `has_modules == false`. A matrix job's `result` is `success` only if every leg succeeded (`fail-fast: false` does not change that). `cancelled`, `failure` and `skipped` all fail the `test`. The export job runs only when the plan and module jobs succeeded (`paranoid-heavy.yml:80-84`), and the kernel job has no `if:` override, so it is skipped (→ aggregate red) when the export is not `success`.

### 4. `run_kernel.sh`: nanoda threads 4 → 1; any verdict change? — No

- nanoda config (`run_kernel.sh:44`): only `num_threads` changed (`${NANODA_THREADS:-1}`). `permitted_axioms` (`propext, Classical.choice, Quot.sound`), `unpermitted_axiom_hard_error:false`, `nat_extension`, `string_extension` and the executable are unchanged. Thread count does not change the checker. No workflow sets `NANODA_THREADS`.
- con-leche/con-ron (`:36-37`): add `--progress`. `--help` of both binaries (Lean v4.35.0 toolchain): "opt-in progress heartbeat on STDERR"; same mode (`--verified` default), same exit codes, "the summary still prints".
- `default`, `lean-paranoid`, `lean4lean` lines and the final `OK` line: unchanged. `set -euo pipefail` unchanged. Kernel job timeout 350 min unchanged (`paranoid-heavy.yml:118`).

### 5. `audit_heavy`, axiom checks and `check_export_scope.py` still run on what is exported, with the same allowed axioms? — Yes

- `paranoid-heavy.yml:104` runs `check_heavy_proofs.sh` (unchanged) in audit mode, `SKIP_REPLAY=1` as before. It runs `audit_heavy` (step 4, `check_heavy_proofs.sh:80`), `#print axioms` of every heavy theorem with the allowlist `propext|Classical.choice|Quot.sound` (step 5, `:82-105`) and `tools/ModuleAxioms.lean` over every heavy module (step 5b, `:109`). Audit mode installs the matrix artifacts only after `install_artifacts.sh` checks one sha256 set per non-root module (`install_artifacts.sh:21-22`) and re-checks them after the build (`check_heavy_proofs.sh:74-77`). The module jobs also run `ModuleAxioms` on their own modules (`check_heavy_module.sh:42`). This is the same pattern as `ci.yml` `heavy-audit`.
- `check_export_scope.py` runs on every shard export with its own roots (`export_heavy_shards.sh:42`).
- `default` kernel = `lake check --from-export` (Lean's axiom check) on every shard; nanoda `permitted_axioms` unchanged.

### 6. Anything in `ci.yml` removed or relaxed? — No

The diff adds two lines (`ci.yml:247-248`: `python3 scripts/heavy_shards.py plan > /dev/null`) and removes none (`grep -c '^-[^-]'` = 0). The added line is a new check: a plan that does not cover the heavy modules fails every push.

### 7. Other weakening, or a job green without checking? — No

- No `|| true`, `continue-on-error` or `exit 0` in the new code. `export_heavy_shards.sh` uses `set -euo pipefail` and fails on an empty module list or empty id list (`:27, :32`).
- Artifact paths: the export job uploads the directory `$RUNNER_TEMP/export` (`paranoid-heavy.yml:107-112`); the kernel job downloads `heavy-export` to `$RUNNER_TEMP/export` and reads `shard-<i>.ndjson` (`:134-142`). Consistent; a wrong path fails at `test -s`.
- Time bounds: export job 180 min and kernel job 350 min unchanged; new jobs `heavy-plan` 5 min, `heavy-module` 150 min, aggregate 5 min.
- Coverage is wider than on origin/main: modules shared by two shard units are checked twice, and the extra realized roots are checked too.

## Notes (non-blocking)

- N1. `paranoid-heavy.yml:45`: `heavy_shards.py plan | awk ...` runs under GitHub's default `bash -e` without `pipefail`, so a `plan` failure on this line alone would not stop the step. It is harmless because line 46 (`shards=$(python3 scripts/heavy_shards.py ids)`) re-runs `plan` and fails the step. Optional: add `set -o pipefail`.
- N2. `ci.yml:248` makes `heavy_shards.py plan` a hard gate on every push. With an empty `HeavyProofs` library the plan fails (no roots / empty shards), while the rest of `ci.yml` accepts an empty heavy matrix. Stricter, not weaker; record it if `HeavyProofs` ever becomes empty.
- N3. Three kernel × shard jobs are expected to stay red (nanoda on shard 0, con-ron on shard 1, flaky leanchecker-paranoid on the `MutexSeqSpec` shard; QUESTIONS.md Q7). This is correct: they fail and are not skipped or excluded. The user must decide Q7; agents must not add an `exclude:` or `continue-on-error` for them.
- N4. `NANODA_THREADS` and `CON_JOBS` are env overrides of thread counts only. They are not set anywhere in the workflows.

## Raw

- `raw/project-decisions/2026-12-15-track-k2-sharded-paranoid-heavy.md` (on `track-k2`): context only; the verdict is from the code.
