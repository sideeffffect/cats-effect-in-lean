import CatsEffectInLean.Props.Phase7.AtomicCell

/-!
# `AtomicCell`: shared definitions of the witnesses and the battery (Phase 7, track A)

Light lemmas (default build). The kernel runs are in the `HeavyProofs` modules (decision 69)
`Proofs/Phase7/AtomicCellBattery*.lean` and `Proofs/Phase7/AtomicCellWitness.lean`.

* `u0`: no user function (every even id throws). `userOK_u0`: it meets `UserOK` (the hypothesis of
  statements 2 and 4).
* `seqBad`: a script whose run halts with another result or trace than the specification;
  `breaks_of_seqBad`: then statement 1 with that variant is false.
* `nluBad`: the same for statement 3 (`acNoLostUpdate`): the run halts and the conclusion fails.
* `exclBad`: a run whose counter shows two effects at once; `breaks_of_exclBad`.
-/

namespace CatsEffectInLean.Proofs.Phase7.AtomicCellDefs

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Codec
open CatsEffectInLean.Props.Phase7.AtomicCell

/-- No user function: every user call throws. -/
def userR : UserResult := { out := .throw { code := 0 } }

def u0 : UserEnv := { call := fun _ _ _ => userR }

theorem callV_even (id : Nat) (hid : id % 2 = 0) (a : Val) (v : View) :
    (envU u0).callV id a v = userR := by
  have h1 : isLibId id = false := by simp [isLibId, hid]
  show CatsEffectInLean.Std.AtomicCell.dispatch (harnessed u0) id a v = _
  simp [CatsEffectInLean.Std.AtomicCell.dispatch, CatsEffectInLean.Std.AtomicCell.dispatch.go,
    CatsEffectInLean.Std.AtomicCell.AL.ofId?, Semaphore.SL.ofId?, Mutex.ML.ofId?, Bracket.BLam.ofId?,
    harnessed, HS.ofId?, h1, u0]

/-- `u0` meets `UserOK`. -/
theorem userOK_u0 : UserOK u0 := by
  refine ⟨by decide, fun id hid arg v => ⟨fun w _ => ?_, ?_⟩, ?_⟩
  · rw [callV_even id hid, callV_even id hid]
  · rw [callV_even id hid]; simp [userR, WF.ResultOK, WF.EffectsOK, WF.OutOK]
  · refine WF.pollOpaque_of_const (envU u0) (fun _ => userR) [] userR
      (fun id arg v hid => callV_even id hid arg v) (by decide) (fun _ _ _ => rfl) ?_ (fun _ _ => rfl)
    intro σ _ k hk
    simp at hk

/-! ## Statement 1 -/

/-- The run of script `ops` halts with another result or trace than `seqSpec`. -/
def seqBad (v k fac init : Nat) (ops : List SOp) (fuel : Nat) : Bool :=
  match seqSpec init ops with
  | some (t, fin) =>
    let s := runOn envB (seqProg k fac (.nat init) ops v) fuel []
    match s.halt with
    | some h => !(h == .done (.succeeded (.nat fin)) && outOf s == t)
    | none => false
  | none => false

theorem breaks_of_seqBad (v k fac init : Nat) (ops : List SOp) (fuel : Nat) (hk : k ≤ 1) (hf : fac ≤ 1)
    (hb : seqBad v k fac init ops fuel = true) : ¬ acSeqSpecV v := by
  intro h
  unfold seqBad at hb
  split at hb
  · rename_i t fin hs
    simp only at hb
    split at hb
    · rename_i hh hh'
      have := h k fac init ops t fin hk hf hs fuel [] hh hh'
      simp [this.1, this.2] at hb
    · simp at hb
  · simp at hb

/-- The run of script `ops` halts as the specification says (variant `v`). -/
def seqGood (v k fac init : Nat) (ops : List SOp) (fuel : Nat) : Bool :=
  match seqSpec init ops with
  | some (t, fin) =>
    let s := runOn envB (seqProg k fac (.nat init) ops v) fuel []
    s.halt == some (.done (.succeeded (.nat fin))) && outOf s == t
  | none => false

/-! ## Statement 3 -/

/-- The conclusion of statement 3 for one halted run, as a Boolean (`true`: it holds). -/
def nluOk (init : Nat) (us : List IncUse) (as : List Act) (s : Sched CounterMask) : Bool :=
  match s.halt with
  | some (.done (.succeeded (.nat fin))) =>
    decide (init + okJoined us (outOf s) ≤ fin) && decide (fin ≤ init + okOps us) &&
    (us.zipIdx.all fun (x, j) =>
      (!(decide (Act.join j ∈ as) && !decide (Act.cancel j ∈ as)) ||
        ((!x.succeeds || (outOf s).any fun r =>
            match r with
            | .pair (.nat 111) (.pair (.nat 0) (.pair (.nat j') (.ocSucceeded _))) => j' == j
            | _ => false) &&
         (!x.raises || decide (joinRecV j (.ocErrored bErr) ∈ outOf s)))))
  | some _ => false
  | none => true

/-- A halted run of statement 3 whose conclusion fails, in the domain (no reader). -/
def nluBad (v k fac init : Nat) (us : List IncUse) (as : List Act) (fuel : Nat) : Bool :=
  let s := runOn envB (prog k fac (.nat init) (us.map IncUse.toUse) as v) fuel []
  s.halt.isSome && !nluOk init us as s

theorem breaks_of_nluBad (v k fac init : Nat) (us : List IncUse) (as : List Act) (fuel : Nat)
    (hk : k ≤ 1) (hf : fac ≤ 1) (hv : ∀ x ∈ us, x.valid = true) (he : AllEnded us.length as)
    (hb : nluBad v k fac init us as fuel = true) : ¬ acNoLostUpdateV v := by
  intro h
  unfold nluBad at hb
  simp only [Bool.and_eq_true, Option.isSome_iff_exists, Bool.not_eq_true'] at hb
  obtain ⟨⟨hh, hhs⟩, hn⟩ := hb
  have := h k fac init us as hk hf hv he fuel [] hh hhs
  obtain ⟨fin, hfin, hlo, hhi, hjo, _⟩ := this
  unfold nluOk at hn
  rw [hhs, hfin] at hn
  have hall : (us.zipIdx.all fun (x, j) =>
      (!(decide (Act.join j ∈ as) && !decide (Act.cancel j ∈ as)) ||
        ((!x.succeeds || (outOf (runOn envB (prog k fac (.nat init) (us.map IncUse.toUse) as v) fuel [])).any
            fun r => match r with
              | .pair (.nat 111) (.pair (.nat 0) (.pair (.nat j') (.ocSucceeded _))) => j' == j
              | _ => false) &&
         (!x.raises || decide (joinRecV j (.ocErrored bErr) ∈
            outOf (runOn envB (prog k fac (.nat init) (us.map IncUse.toUse) as v) fuel [])))))) = true := by
    rw [List.all_eq_true]
    rintro ⟨x, j⟩ hmem
    have hj : us[j]? = some x := by
      rw [List.mem_zipIdx_iff_getElem?] at hmem; simpa using hmem
    by_cases hjo' : JoinedOnly as j
    · obtain ⟨h1, h2⟩ := hjo j x hj hjo'
      have hA : (!x.succeeds || (outOf (runOn envB (prog k fac (.nat init) (us.map IncUse.toUse) as v) fuel [])).any
            fun r => match r with
              | .pair (.nat 111) (.pair (.nat 0) (.pair (.nat j') (.ocSucceeded _))) => j' == j
              | _ => false) = true := by
        cases hs : x.succeeds
        · rfl
        · obtain ⟨y, hy⟩ := h1 hs
          simp only [Bool.not_true, Bool.false_or]
          exact List.any_eq_true.mpr ⟨_, hy, by simp [joinRecV, hns]⟩
      have hB : (!x.raises || decide (joinRecV j (.ocErrored bErr) ∈
            outOf (runOn envB (prog k fac (.nat init) (us.map IncUse.toUse) as v) fuel []))) = true := by
        cases hr : x.raises
        · rfl
        · simp [h2 hr]
      simp only [hA, hB, Bool.and_self, Bool.or_true]
    · have : (decide (Act.join j ∈ as) && !decide (Act.cancel j ∈ as)) = false := by
        by_cases hjn : Act.join j ∈ as
        · have hc : Act.cancel j ∈ as := Classical.byContradiction fun hc => hjo' ⟨hjn, hc⟩
          simp [hjn, hc]
        · simp [hjn]
      simp [this]
  simp only [hall, Bool.and_true, Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_le] at hn
  omega

/-! ## Statement 2 -/

theorem breaks_of_exclBad (v k fac : Nat) (init : Val) (us : List Use) (as : List Act) (fuel : Nat)
    (cs : List PChoice) (hk : k ≤ 1) (hb : 1 < highest (runOn (envU u0) (prog k fac init us as v) fuel cs)) :
    ¬ acExclusiveV v := by
  intro h
  have := h u0 userOK_u0 k fac init us as fuel cs hk
  omega

end CatsEffectInLean.Proofs.Phase7.AtomicCellDefs
