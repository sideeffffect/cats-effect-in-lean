# Track K: paranoid workflow, nanoda memory (2026-12-15)

Source: own measurements of the track K agent on `e5e861c` (Lean v4.35.0, local machine with 125 GB).
Review batch 23, condition C4 (Phase 8 gate).

## Symptom

- `paranoid.yml` (job "Independent kernels", `lake check --paranoid`) failed twice: run 49373652540
  (`63f257e`) and run 49405964684 (`55fc368`). Both: "The hosted runner lost communication with the
  server" after about 65 min. Last success: run 47833636291 on `968c2c2` (2026-12-07), 17 min,
  lean4lean "checked 75134 declarations", nanoda 63 s.
- Local `lake check --paranoid` on `e5e861c` (orchestrator): 26.5 min, `error: nanoda exited with 143`;
  nanoda RSS at least 27.4 GB. The other five kernels accepted (185,672 declarations).

## Measurements

The default export (`LAKE_CHECK_EXPORT=1 lake check`, the export of `lake check`): 851 MB.

nanoda (`nanoda_bin`, the config of `lake check`: `num_threads` 4), in a systemd scope with a memory cap:

| Export | Size | Result |
|---|---|---|
| default target, `e5e861c` | 851 MB | killed at the 20 GB cap after 97 s; RSS grows about 5 GB per 15 s |
| same, `num_threads` 1 | 851 MB | killed at the 22 GB cap after 7 min; RSS grows about 3 GB per min |
| `leanexport Lean` (only `import Lean`, 164,016 declarations) | 742 MB | killed at the 20 GB cap after 86 s |
| default target after the fix | 439 MB, 78,685 declarations | accepted, 60 s, peak 3.6 GB |

Per module (export roots = the constants of one module, `leanexport M -- <constants>`, so the export is
the module and its dependency closure): every module changed since `968c2c2` needs at most 0.9 GB
(`num_threads` 4; `MapRefAccess` 891 MB, `DequeueTakeN` 884 MB, `DequeueFrontN` 722 MB; all others
below 340 MB). With `num_threads` 1 the peak of an export of three modules (738 MB) is the maximum of
the single modules (322, 734, 394 MB), not their sum: nanoda frees the memory of a declaration.

## Cause

`lake check --paranoid` exports the whole environment of the default target, imports included.
Track P (`6a3f824`, before `63f257e`) added `Proofs/Phase8/SyncHandoffTactic.lean` and track P2
added `Proofs/Phase8/SymRun.lean`, both with `import Lean` (Meta-level tactics `step_norm`, `sym_run`),
to the default target (through `Registry.lean`). So the export got the Lean library: 164,016 of
185,672 declarations, 742 of 851 MB. nanoda cannot check the Lean library in 20 GB (also with one
thread). Our own declarations are not the problem.

## Fix

1. The proof modules that use the tactics (`MutexSeqSpec`, `SyncHandoff`, with `SyncHandoffA`,
   `SyncHandoffB`, `SyncHandoffTactic`, `SymRun`, `SymRunAC`, `SingleFiber*`, `SeqEnv`, `ACEnv`,
   `ACSeqDefs`, `ACSeqStep`) are now in `HeavyProofs` (decision 69 layout). Their registry entries
   `std.Mutex.lock.seqSpec` and `std.Queue.Synchronous.tryHandoff` moved to `RegistryHeavy.lean`
   (like `std.Semaphore.seqSpec`). No default module imports `Lean` now.
2. A heavy module must have no `partial` constant (`tools/ModuleAxioms.lean`; nanoda and the con-*
   kernels reject `<f>._unsafe_rec`, which Lean 4.35 adds for every recursive `def`). The 14
   recursive tactic functions are rewritten without a recursive `def`: loops (`unfoldToId`,
   `natNorm'.lit?`), and `fuelFix` (`Proofs/Phase8/FuelFix.lean`, `Nat.rec`) for the recursive
   ones (`unblock`, `explain`, `symNorm` group, `unblock`/`guided` of `step_norm`). `Chain` is
   `noncomputable`. Depth bounds: `symNorm` and `step_norm` 10,000 levels, `unblock` 64, `explain` 40
   (the old depth checks 40 and 30 end the recursion first).
3. Cost of `fuelFix` (measured): the compiled `Nat.rec` builds all levels on each top-level call
   (about 0.2 µs per level: 20 ms for 100,000 levels, 2 ms for 10,000), also for a top-level
   constant (the interpreter does not cache it). So the mutually recursive functions of one tactic
   are one `fuelFix` over a structure, and the recursive calls use the levels already built.

No kernel is dropped and no gate changed: the moved modules get the heavy checks (sandboxed build,
axioms and no partial constant, `leanchecker`, and all six kernels in `paranoid-heavy.yml` with the
heavy constants as export roots).

## Verification (local, 16 hardware threads)

- `lake check --paranoid` on the merged branch (contains `6ec2b33` and `2c07df1`): exit 0, 19:52 min,
  all six kernels accept (lean4lean 78,791 declarations, con-leche and con-ron 78,794). Peak RSS per
  process (sampled every 5 s): con-leche 11.5 GB, con-ron 7.7 GB, leanchecker-paranoid 3.5 GB,
  nanoda 3.0 GB, leanchecker 2.9 GB, lean4lean 2.9 GB. Before the merge: same result, 17:37 min.
- con-leche starts one worker per hardware thread. With `--jobs=4` (a GitHub runner has 4 vCPUs) on
  the same export: 6.0 GB, 127 s.
- `scripts/check_heavy_module.sh` on the 14 moved modules: OK (sandboxed builds, 1,248 constants, no
  forbidden axiom, no partial or unsafe constant, `leanchecker`), 6 min. On `SemSeqSpec`, `ACSeqK0`,
  `ACSeqK1`, `ACSeqSpec` (rebuilt with the new `sym_run`): OK, 54 min; build times 323 s, 1,427 s,
  1,401 s, 1 s (before: 280 s, 1,244 s, 1,218 s on a less loaded machine).
- Export of the 14 moved modules with their constants as roots (85 MB, 16,743 declarations;
  `check_export_scope.py` OK): all six kernels accept (`scripts/run_kernel.sh`); nanoda 6.5 s,
  0.5 GB.
