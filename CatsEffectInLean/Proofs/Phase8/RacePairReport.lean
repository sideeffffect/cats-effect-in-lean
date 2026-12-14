import CatsEffectInLean.Props.Phase8.RacePairReport
import CatsEffectInLean.Model.EnumP

/-!
# CE-0141: an unjoined failed `racePair` loser is never reported (Phase 8, track E)

Refutes `racePairLoserReported` (`Props/Phase8/RacePairReport.lean`). User code (constant):
id 10 `_ => IO.unit`. `fb = IO.raiseError(E7)`, `k = 10` (`w = IO.unit`, the handle is ignored).
(A first witness with `cede`s needed more than 20 GB for the kernel set; this one has 430 states.)

* `start(fb) >> w`: one run (schedule `startCs`) reports `E7` (kernel run).
* `racePair(IO.unit, fb) >> w`: the exact outcome set (`outcomesPList`, all schedules with
  preemption) has no report at all (kernel).
-/

namespace CatsEffectInLean.Proofs.Phase8.RacePairReport

open CatsEffectInLean.Model
open CatsEffectInLean.Props.Phase8.RacePairReport

def cR : Nat → UserResult
  | 5 => { out := .prog (.pure .unit) }
  | _ => { out := .throw { code := 0 } }

def cu : UserEnv where
  call id _ _ := cR (id / 2)

def fb : IO := .error { code := 7 }
def w : IO := .pure .unit

theorem calls (id : Nat) (arg : Val) (v : View) :
    WF.CallOK (Lib.idFree fun _ => false) [] cu id arg v := by
  refine ⟨fun _ _ => rfl, ?_⟩
  show WF.ResultOK _ _ v (cR (id / 2))
  by_cases h : id / 2 = 5
  · rw [h]; simp [cR, WF.ResultOK, WF.EffectsOK, WF.OutOK, WF.progOK, WF.subA, Val.handles]
  · have : cR (id / 2) = { out := .throw { code := 0 } } := by
      unfold cR; split <;> simp_all
    rw [this]; simp [WF.ResultOK, WF.EffectsOK, WF.OutOK]

theorem opaque' : WF.PollOpaque cu := by
  refine WF.pollOpaque_of_const cu (fun id => cR (id / 2)) [10]
    { out := .throw { code := 0 } } (fun _ _ _ _ => rfl) (by decide +kernel) ?_ ?_ (fun _ _ => rfl)
  · intro id hid hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    have h : id / 2 ≠ 5 := by omega
    show cR (id / 2) = _
    unfold cR; split <;> simp_all
  · intro σ _ k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    subst hk; simp [cR, WF.rnResult, WF.rnIO, WF.rnVal]

theorem wf (p : IO) (hp : WF.progOK (Lib.idFree fun _ => false) (([] : List Handle).contains ·) p = true) :
    WellFormedIO cu p :=
  ⟨hp, fun id _ arg v => calls id arg v, opaque'⟩

/-- Found by a search over short prefixes. -/
def startCs : List PChoice := [.pick 0, .pick 0, .pick 0, .preempt] ++ List.replicate 50 (.pick 0)

theorem startRun : (runObsP {} counterMaskModel cu 400 startCs (startP fb 10)).map
    (fun o => o.reports.contains { code := 7 }) = some true := by decide +kernel

theorem raceSet : (outcomesPList {} counterMaskModel cu 20000 (raceP fb 10)).map
    (fun l => l.all fun o => o.reports.isEmpty) = some true := by decide +kernel

/-- CE-0141: the unjoined `racePair` loser's failure `E7` is never reported, although the same
program with `start` reports it. -/
theorem racePairLoserReported_refuted : ¬ racePairLoserReported := by
  intro h
  have hs : ∃ o, outcomesP {} counterMaskModel cu (startP fb 10) o ∧ ({ code := 7 } : Err) ∈ o.reports := by
    have hr := startRun
    cases ho : runObsP {} counterMaskModel cu 400 startCs (startP fb 10) with
    | none => rw [ho] at hr; cases hr
    | some o =>
      rw [ho] at hr
      exact ⟨o, ⟨400, startCs, ho⟩, by simpa using hr⟩
  obtain ⟨o, ho, he⟩ := h cu fb w 10 rfl (fun _ _ => rfl) (wf _ (by decide +kernel))
    (wf _ (by decide +kernel)) _ hs
  have hr := raceSet
  cases hl : outcomesPList {} counterMaskModel cu 20000 (raceP fb 10) with
  | none => rw [hl] at hr; cases hr
  | some l =>
    rw [hl] at hr
    have hmem := (outcomesPList_sound {} counterMaskModel cu hl o).mp ho
    have hall : ∀ x ∈ l, x.reports.isEmpty = true := by simpa using hr
    have := hall o hmem
    rw [List.isEmpty_iff] at this
    rw [this] at he
    cases he

end CatsEffectInLean.Proofs.Phase8.RacePairReport
