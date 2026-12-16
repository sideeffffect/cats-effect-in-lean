# Track K2: sharded paranoid heavy workflow (decision 86, 2026-12-15/16)

Source: own measurements of the track K2 agent (GitHub runs below, `gh run view`; local runs on Lean v4.35.0 under a 20 GB systemd memory cap, one heavy process at a time). Do not edit.

## Measured cause (runs 49405971454 and 49453187738)

- Export job: the step "Build heavy proofs in the sandbox and audit" took 2 h 45 min (55fc368, 168 modules, sum of the sandboxed builds 155 min) and more than 3 h (8e5ffce, 178 modules, 172 min before the cancel). The export step (`HeavyDecls` plus `leanexport`) took 11 s. So the serial sandboxed build is the cause, not the export.
- Kernel jobs (55fc368): default 132 min, lean-paranoid 210, lean4lean 156, nanoda 49, con-leche 316, con-ron more than 350 (cancelled).

## Change (branch `track-k2`)

- `.github/workflows/paranoid-heavy.yml`: `heavy-plan` (matrix of `heavy_closure.py --matrix --groups 8`: 21 jobs, and the shard ids), `heavy-module` (sandboxed builds, `SKIP_REPLAY=1`, 150 min), `paranoid-heavy-export` (installs the artifacts, builds the roots, `audit_heavy`, axioms: `check_heavy_proofs.sh` with `HEAVY_ARTIFACTS_IN`, `SKIP_REPLAY=1`; then `scripts/export_heavy_shards.sh`), `paranoid-heavy-kernel` (6 kernels × each shard, 350 min each), `paranoid-heavy` (aggregate: fails unless every job succeeded).
- `scripts/heavy_shards.py`: the plan and the coverage check. Units are heavy roots, joined when the closure of one root holds another. `ISOLATED` units (`ACSeqSpec`, `MapRefWitness`) get shards 0 and 1; the other units go to 5 shards, balanced by the CI build time of each module (`scripts/heavy_weights.json`, 179 modules from the two logs; 120 s for a module without a weight). `check` fails unless the shard ids are the planned ids, each shard module list is the planned one, the union of the shard module lists is the full heavy module list, and the union of the shard roots contains the full `HeavyDecls` list.
- `scripts/export_heavy_shards.sh`: for each shard, `HeavyDecls` of its modules (explicit roots), `leanexport <modules> -- <roots>` in the sandbox, `check_export_scope.py` (unchanged); then `heavy_shards.py check`.
- `scripts/run_kernel.sh`: nanoda `num_threads` 1 (was 4, the `lake check` value; same checker, same verdict, as `--jobs=1` for con-*); `--progress` for con-leche and con-ron (log only).
- `.github/workflows/ci.yml` `heavy-plan`: runs `heavy_shards.py plan`, so a plan that does not cover the heavy modules fails on every push.

## Realized constants (run 49538334680)

The first coverage check failed: the union of the shard roots held 2 names that the full `HeavyDecls` list did not have (`CatsEffectInLean.Props.Phase7.AtomicCell.HS.ofId?.eq_1`, `CatsEffectInLean.Std.AtomicCell.AL.ofId?.eq_1`); no name was missing. A realized constant belongs to the first module in import order that realized it. In the full import a default-target module realized it first; in the shard import that module is absent, so a heavy module owns it. Each shard root exists in the full environment (imports only add), so an extra root is a constant that the full import gives to a default-target module. The check now requires full list ⊆ union and prints the extra roots.

## Run 49555466426 (71bcf4a; 6 balanced shards, nanoda with 4 threads)

Build: 21 module jobs, at most 21 min; audit and export 57 min, export step 53 s. Shard exports: 124, 32, 84, 25, 28, 99 MB. Coverage: 189 of 189 modules, 5,168 roots for 5,166 HeavyDecls constants (the 2 extra roots above). Kernel jobs (min):

| shard | default | lean-paranoid | lean4lean | nanoda | con-leche | con-ron |
|---|---|---|---|---|---|---|
| 0 | 1 | 2 | 2 | lost runner, 48 | 2 | 1 |
| 1 | 41 | 62 | 41 | 14 | 68 | 17 |
| 2 | 34 | 54 | 41 | 14 | 58 | 21 |
| 3 | 34 | 47 | 38 | 17 | 78 | 27 |
| 4 | 39 | 43 | 36 | 19 | 58 | cancelled, 350 |
| 5 | 14 | 26 | 20 | lost runner, 7 | 35 | 15 |

## Run 49651455308 (20983d5; ISOLATED shards 0 and 1, 5 balanced shards, nanoda 1 thread)

Build: module jobs at most 22 min; audit and export 79 min. Kernel jobs (min):

| shard | default | lean-paranoid | lean4lean | nanoda | con-leche | con-ron |
|---|---|---|---|---|---|---|
| 0 (ACSeq family) | 2 | 2 | 1 | lost runner, 57 | 1 | 1 |
| 1 (MapRefWitness) | 10 | 17 | 11 | 11 | 21 | cancelled, 350 |
| 2 | 34 | 46 | 42 | 25 | 54 | 15 |
| 3 | 36 | 52 | 42 | 39 | 64 | 24 |
| 4 | 32 | 48 | 34 | 29 | 71 | 27 |
| 5 | 17 | 26 | 21 | 19 | 30 | 14 |
| 6 | 20 | lost runner, 64 | 31 | 22 | 50 | 19 |

39 of 42 kernel jobs accept. No kernel rejected a constant; the 3 failures are resource limits.

## Local measurements (exports of the runs above)

- nanoda, shard 5 of run 49555466426 (99 MB): `num_threads` 4: accepts, 5:44 min, peak RSS 16.4 GB (the runner has 16 GB); `num_threads` 1: accepts, 17.5 min, 9.3 GB.
- nanoda, shard 0 (ACSeq family, 124 MB), `num_threads` 1: OOM kill at the 20 GB cap after about 6 min (RSS 5.0, 9.0, 15.5, 16.6, 17.5 GB after 1 to 5 min). nanoda has no option that lowers memory (its config has 15 fields: threads, extensions, axioms, printing). ACSeqK0, ACSeqK1, ACSeqSpec were in no heavy paranoid export before (not in 55fc368; run 49453187738 reached no kernel).
- con-ron, shard 4 of run 49555466426, `--jobs=1 --progress`: 4,502 of 6,928 checks in about 66 s; then no further check line in 118 min (stopped by the 2 h limit of a background task). con-ron prints a check line after the check completes; the next check is `MapRefWitness.seq_sat_7._proof_1_1` (`decide +kernel`, `seqGood ... script 400`). In CI (run 49651455308, shard 1) that one check took 18,015 s (300 min). Lean's kernel checks all 9 `seq_sat_*` in about 11 min (the module build).
- leanchecker-paranoid, shard 6 of run 49651455308 (98 MB): accepts, 31 min, peak RSS 17.2 GB, one thread (99 % CPU). RSS stays mostly below 5 GB with short spikes (17.1 GB at about 19 min, 12.9 GB at about 28 min). Export prefixes (a prefix that ends at a declaration is a valid export): 60 % of 17,568 declarations 35 s, 2.4 GB; 80 % 37 s, 2.4 GB; 90 % 6 min, 4.4 GB; up to `MutexSeq.lockSeg` 6.5 min, 4.4 GB; 95 % 19 min, 17.2 GB. The largest declaration between the last two cuts is `MutexSeq.nestedSeg` (39,032 export lines), so it most likely holds the peak (inference, not cut separately). The same declarations passed lean-paranoid in run 49555466426 (shard 2, 54 min): at the 16 GB edge.

## Consequences

- The build and export now fit (at most 22 min per module job, 79 min audit and export). The coverage check runs on every paranoid run.
- More shards cannot fix the 3 failures: each comes from one declaration or one family that a shard cannot split (an aggregating root's export holds its whole closure). They are user decisions: QUESTIONS.md Q7. All 6 kernels stay in the matrix for every shard; no module, constant or allowlist changed.
