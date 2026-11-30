# Track P7D: partial constants in the heavy root export (2026-11-30)

Source: GitHub run 46364015830 (manual "Paranoid kernel check (heavy proofs)" on e44f0f1),
its `heavy-export` artifact, own local runs. Do not edit.

## Failure

- Export job: success. Kernel jobs: default success (70 min on CI); nanoda (job 141702010447)
  `panicked at src/parser.rs:784:17: assertion failed: !matches!(safety,
  DefinitionSafety::Unsafe | DefinitionSafety::Partial)`, exit 101; con-ron (141702010460) and
  con-leche (141702010627) `declined: definition with safety 'partial' (--verified)`, exit 2.
  lean4lean and lean-paranoid were still running when this note was written.
- The logs do not name the constant. Scan of the CI artifact (`def`/`opaque`/`thm` records with
  `safety` other than `safe`, and unsafe inductive types): 9,034 definitions, exactly 3 partial,
  0 unsafe:
  - `CatsEffectInLean.Proofs.Phase7.DispatcherCommon.schedAux._unsafe_rec`
  - `CatsEffectInLean.Proofs.Phase7.QueueWrongFunction.isSublistB._unsafe_rec`
  - `CatsEffectInLean.Model.EnumPExamples.chain._unsafe_rec`
  The local root export of the same module set has the same 3.

## Cause

- All three are recursive `def`s (plain structural recursion) in heavy modules. Lean 4.35's
  compiler adds `<f>._unsafe_rec` (safety `partial`) for a recursive `def` (test: a structural
  `def` gets it; a `noncomputable def` or a `def` through `Nat.rec` does not).
- Before e44f0f1 the export had no roots: `dumpEnv` skips internal names, and the safe `<f>`
  does not use `<f>._unsafe_rec`, so it was never exported. With explicit roots (every constant of
  every heavy module, HeavyDecls) it is a root.
- Default-target modules also have `_unsafe_rec` constants, but they are not roots of any
  export (`lake check --paranoid` exports without roots).

## Fix (source removed; no gate changed)

- `schedAux` (used at run time by `tools/DispRuns/Dump.lean`) and `chain`: written with
  `Nat.rec` (the code generator supports `Nat.rec`; checked `#eval`). `isSublistB`: written with
  `List.foldl` (greedy match); the code generator does not support `List.rec`
  ("code generator does not support recursor `List.rec` yet").
- Same values: old vs new forms compared by `#eval` on generic copies: `isSublistB` on all
  121 x 121 pairs of lists over {0,1,2} up to length 4; `schedAux` for 40 seeds x 60 lengths;
  `chain` for n < 30. All proofs that use them are `decide +kernel` / `rfl`.
- Guard: `tools/ModuleAxioms.lean` (runs per heavy module in the required heavy matrix, and over
  all heavy modules in the heavy audit) now also fails on an `unsafe` or `partial` constant.
  So a new recursive `def` in a heavy module fails on the PR, not in the weekly kernels.
