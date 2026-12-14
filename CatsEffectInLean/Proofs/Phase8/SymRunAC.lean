import CatsEffectInLean.Proofs.Phase8.SymRun
import CatsEffectInLean.Proofs.Phase8.ACEnv

/-!
# `sym_run_ac`: symbolic runs of the sequential `AtomicCell` harness (track P3)

The tactic `sym_run` of track P2 (`SymRun.lean`) with the dispatcher profile of `envB`
(`ACEnv.lean`): the family `AtomicCell.dispatch.go behavedU`, the lemmas `go_succP`, `go_libP`,
`go_userP`, and the script codec lemma `sopsOf_sopsV` in the `simp` set.

* `sym_run_ac n`: as `sym_run n`.
* `sym_run_ac_cede n`: as `sym_run_ac n` with a metavariable target; the run also stops at the
  first state at `.flatMap .cede k` (the loop of a behaviour that cedes).
-/

namespace CatsEffectInLean.Proofs.Phase8.SymRunAC

open Lean Elab Tactic Meta
open CatsEffectInLean.Proofs.Phase8.SymRun

/-- The profile of `envB` (`Props/Phase7/AtomicCell.lean`, statement 1). -/
def acProfile : Profile where
  goE := mkApp (mkConst ``CatsEffectInLean.Std.AtomicCell.dispatch.go) (mkConst ``CatsEffectInLean.Props.Phase7.AtomicCell.behavedU)
  u := mkConst ``CatsEffectInLean.Props.Phase7.AtomicCell.behavedU
  goStepP := ``ACEnv.goStepP
  goAtP := ``ACEnv.goAtP
  goUserP := some ``ACEnv.goUserP
  succ := ``ACEnv.go_succP
  lib := ``ACEnv.go_libP
  user := some ``ACEnv.go_userP
  simpExtra := [``ACEnv.sopsOf_sopsV]

elab "sym_run_ac" n:num : tactic => symRunWith acProfile n.getNat
elab "sym_run_ac_cede" n:num : tactic => symRunWith acProfile n.getNat (stopCede := true)

end CatsEffectInLean.Proofs.Phase8.SymRunAC
