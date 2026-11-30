# Track P7D: the two CI defects of decision 69 (2026-11-30)

Source: own runs; GitHub runs 46262731904 (paranoid) and 45677317664 (CI, green). Do not edit.

## Paranoid export check (run 46262731904)

- Failure: "export: 66921 declarations; expected heavy constants: 693; missing: 74"; all names from
  `Proofs/Phase7/DispatcherCommon` and `DispatcherBattery`.
- Local reproduction (`leanexport` of DispatcherCommon alone): 117 expected, 49 missing. All 49 are
  internal names (a component starts with `_`): `_private.<Module>.0.<f>.match_N.eq_N` (35),
  `...match_N.splitter` (12), `schedAux._sunfold`, `schedAux._unsafe_rec`; in DispatcherBattery
  also `_simp_N_M`. Lean realizes them on demand during elaboration; `tools/HeavyDecls.lean` lists
  them with the module; `lean4export` 3.1.0 exports an internal name only when an exported
  declaration uses it. None of the 49 is referenced by any exported declaration (`const` records).
- Fix: `scripts/check_export_scope.py` allows a missing name only if it is internal **and**
  unreferenced, and prints each; a missing public name, or a missing internal name that the export
  refers to, still fails (both negative cases tested).
- Local run of the paranoid first job on the full heavy set (122 modules): sandboxed build + audit
  exit 0 (532 s), export exit 0 (31 s, 400 MB), scope exit 0: 76,289 declarations, 2,476 expected,
  268 internal unreferenced allowed, missing 0. The default-kernel replay of the export was stopped
  by the tool time limit (> 2 h locally under load); not finished locally.

## CI time of "Lean build and proof checks" (run 45677317664, 4-vCPU runner, green)

| step | min |
|---|---|
| lean-action: `lake build --wfail` | 10.5 |
| lean-action: leanchecker | 8.1 |
| lean-action: axiom audit | 0.1 |
| `lake check` (sandboxed build, export, default kernel) | 25.8 |
| registry audit + self-test | 0.6 |
| difftest decoder | 3.5 |

- Build times (sum 2,307 s CPU): the Phase 7 witness/battery modules dominate (SupervisorWitness
  272 s, MonadCancelLaws 223, QueueBatteryConcOther 171, QueueWrongFunction 141, ...). The
  Dispatcher modules are not in the default target (heavy since track P7D).
- `lake check` takes no module arguments; it checks the default targets.
- Moved 18 modules (no registry `thm`, imported by no default module; 1,718 s of the 2,307 s) to
  `HeavyProofs` roots: SupervisorWitness, QueueBatteryConcOther, QueueWrongFunction,
  QueueBatteryAsyncOther, SemaphoreWitness, SemaphoreBattery, SyncStepTwin, QueueBatteryConc,
  LatchWitness, QueueBatteryAsync, LatchBattery, ParTraverseWitness, EnumPExamples,
  QueueBatterySync, QueueWitness, QueueBatteryHonest, ResourceUseExamples, QueueBatteryFactory.
  Kept: MonadCancelLaws and BracketFullTwin (the registry imports them).
- They are still built in the sandbox and replayed (`leanchecker`) in the required `heavy-proofs`
  matrix (117 entries); new `tools/ModuleAxioms.lean` checks the axioms of every constant of each
  heavy module (heavy matrix entry and heavy audit step 5b), the coverage that `lake check` gave.
- Same machine, cached build: `lake check` 1,860 s before (114 modules), 261 s after (96 modules).
- Estimate for CI: build ~3-4 min, leanchecker ~2 min, `lake check` ~4 min (25.8 × 261/1,860 =
  3.6), decoder 3.5, rest ~1: about 14-16 min (was 49-55).
- Risk: the weekly paranoid kernel jobs now also replay these 18 modules (about 1,600 s more for
  the default kernel locally); the other kernels may be slower. Not measured.
