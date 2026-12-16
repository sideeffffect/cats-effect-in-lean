import CatsEffectInLean.Proofs.Phase8.OneChildHarness

/-!
# The Queue harness as a `OneChildHarness.Harness` (track Q11, batch 8.16)

`qN`: the five closure terms of the Queue harness (`Props/Phase7/Queue.lean`, closures `QH`).
With `qN`, the generic families of `OneChildHarness.HN` are, by definition, the families of
`QueueSegs`, `QueueFam2`, `QueueFam3`, `QueueFamL` and `JoinRoot` (each `rfl` below).

`qHI`: the Queue harness record. Every field is an existing lemma of tracks Q3–Q7 (symbolic runs
of the real `henv`); no new proof.
-/

namespace CatsEffectInLean.Proofs.Phase8.QueueHI

open CatsEffectInLean.Model CatsEffectInLean.Model.Codec CatsEffectInLean.Props.Phase7.Queue
open CatsEffectInLean.Proofs.Phase8.SeqEnv CatsEffectInLean.Proofs.Phase8.MSymRun
open CatsEffectInLean.Proofs.Phase8.FamChain
open CatsEffectInLean.Proofs.Phase8.QueueFam (LS)
open CatsEffectInLean.Proofs.Phase8.OneChildHarness

set_option autoImplicit false

/-- The closure terms of the Queue harness. -/
def qN : HN where
  jNext o fs js := (QH.joinNext o fs js).fn
  jRec o fs j js := (QH.joinRec o fs j js).fn
  cNext o t := (QH.cancelNext o t).fn
  drIO o := drainIO o
  sIO o s := scriptIO o 0 s

/-! ## The generic families with `qN` are the Queue families -/

theorem j0R_eq (o : Nat) : qN.j0R o = QueueFam2.j0R o := rfl
theorem jp1_eq (o : Nat) : qN.jp1 o = QueueSegs.jp1 o := rfl
theorem jp4_eq (o : Nat) : qN.jp4 o = QueueSegs.jp4 o := rfl
theorem jp7_eq (o : Nat) : qN.jp7 o = QueueSegs.jp7 o := rfl
theorem jp8_eq (o : Nat) : qN.jp8 o = QueueSegs.jp8 o := rfl
theorem rootWaitG_eq (o : Nat) : qN.rootWaitG o = QueueSegs.rootWaitG o := rfl
theorem rootWokenG_eq (o : Nat) : qN.rootWokenG o = QueueFam2.rootWokenG o := rfl
theorem dr_eq (o : Nat) : qN.dr o = QueueSegs.dr o := rfl
theorem drL_eq (o : Nat) : qN.drL o = QueueFamL.drL o := rfl
theorem cBL_eq (o : Nat) : qN.cBL o = QueueFamL.cBL o := rfl
theorem childNew_eq (o : Nat) : qN.childNew o = QueueSegs.childNew o := rfl
theorem jStartL_eq (o : Nat) : qN.jStartL o = QueueFamL.jStartL o := rfl

/-- The Queue harness record. -/
def qHI : Harness where
  N := qN
  env := envOfG qG
  j0_jp1 := QueueFam3.j0_jp1_M
  jp1_jp2 := QueueFam3.jp1_jp2_M
  jp2_jp3 := QueueFam3.jp2_jp3_M
  jp3_jp4 := QueueFam3.jp3_jp4_M
  jp4_jp5 := QueueFam3.jp4_jp5_M
  jp5_jp6 := QueueFam3.jp5_jp6_M
  jp6_jp7 := QueueFam3.jp6_jp7_M
  jp7_jp8 := QueueFam3.jp7_jp8_M
  j0_done_D := QueueFam3.j0_done_D
  jp4_done_D := QueueFam3.jp4_done_D
  jp7_res_D := QueueFam3.jp7_res_D
  jn_cn_D := QueueFam3.jn_cn_D
  cn_dr_D := QueueFam3.cn_dr_D
  end_none := QueueFamL.end_none_L
  end_init := QueueFamL.end_init_L
  end_wait := QueueFamL.end_wait_L
  woken_resume := QueueFam2.rootWokenG_resume

theorem qHI_env : qHI.env = envOfG qG := rfl

end CatsEffectInLean.Proofs.Phase8.QueueHI
