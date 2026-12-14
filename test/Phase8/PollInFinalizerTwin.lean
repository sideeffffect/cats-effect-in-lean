import CatsEffectInLean.Proofs.Phase8.PollInFinalizerFixed
import CatsEffectInLean.Model.EnumP

/-!
# CE-0140 fixed twin on all schedules (compiled evaluation)

Exact outcome sets (`outcomesPList`, all `PChoice` schedules with preemption) of the inputs of
`Proofs/Phase8/PollInFinalizer.lean`. The spec mask model (the fixed twin) meets the claims of
`guaranteeFinalizerOnce` and `bracketReleaseOnce` in every observation; the v3.7.1 mirror breaks
both. Run: `lake env lean test/Phase8/PollInFinalizerTwin.lean` (silent on success).
-/

namespace CatsEffectInLean.Proofs.Phase8.PollInFinalizerTwin
open CatsEffectInLean.Model
open CatsEffectInLean.Props.Phase6.Bracket
open CatsEffectInLean.Proofs.Phase8.PollInFinalizer
open CatsEffectInLean.Proofs.Phase8.PollInFinalizerFixed

def obs {M : Type} [DecidableEq M] (mm : MaskModel M) (a0 : IO) (g : Nat) : Option (List Obs) :=
  outcomesPList {} mm (henv a0 pu) 20000 (harness g 2 6)

#guard (obs specMaskModel (.pure .unit) 1).any (·.all finClaim)
#guard (obs specMaskModel (.pure (.nat 5)) 0).any (·.all relClaim)
#guard (obs counterMaskModel (.pure .unit) 1).any (·.any fun o => !finClaim o)
#guard (obs counterMaskModel (.pure (.nat 5)) 0).any (·.any fun o => !relClaim o)

end CatsEffectInLean.Proofs.Phase8.PollInFinalizerTwin
