# Decision 69 closed: CI evidence (2026-11-30)

Source: orchestrator note. GitHub Actions runs on `sideeffffect/cats-effect-in-lean`.

1. Main Lean job time. CI run 46352887847 on `f527355`: "Lean build and proof checks" took 10.9 min (before: 49-55 min against a 60 min limit; run 45677317664). All required jobs passed. No check was removed: the 18 moved modules build, replay and pass the axiom check in the required heavy-proofs matrix.
2. Paranoid export scope. A first fix (relax `check_export_scope.py` for internal unreferenced constants) was rejected by the orchestrator as a gate weakening and not applied. The applied fix gives every heavy constant to `leanexport` as an explicit root (`e44f0f1`).
3. That root export pulled 3 `partial` constants (`<f>._unsafe_rec` of recursive defs) into the export. Run 46364015830: nanoda, con-ron and con-leche rejected them; default, lean4lean and lean-paranoid accepted the export. Fix `9a3bbcc`: the 3 defs use `Nat.rec` / `List.foldl`; `tools/ModuleAxioms.lean` now also fails on unsafe or partial constants.
4. Run 46395044722 (manual "Paranoid kernel check (heavy proofs)" on `9a3bbcc`): export and all 6 kernels (default, lean-paranoid, lean4lean, nanoda, con-leche, con-ron) succeeded.
5. A transient elan installer download error (`curl: (22) ... 404`) failed 8 heavy-module jobs of CI run 46395029129; a rerun of the failed jobs succeeded. GitHub API returned HTTP 502 at the same time.
