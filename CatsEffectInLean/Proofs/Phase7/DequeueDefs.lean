import CatsEffectInLean.Props.Phase7.Dequeue

/-!
# `Dequeue`, `PQueue`: shared definitions of the witnesses and the battery (Phase 7, track D)

Light lemmas (default build). A kernel run (`decide +kernel`) of `dqSeqBad`/`pqSeqBad` on one
script gives `¬ DqSeqSpecV v` / `¬ PqSeqSpecV v` through `dq_breaks`/`pq_breaks` (decision 63).
-/

namespace CatsEffectInLean.Proofs.Phase7.Dequeue

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Codec
open CatsEffectInLean.Props.Phase7.Dequeue
open CatsEffectInLean.Std.Dequeue (DOp)

/-- The order of the witnesses and the difftest. -/
abbrev le := CatsEffectInLean.Std.PQueue.natLe

/-- The one-fiber run of statement 1 / 9 (default schedule, fuel 3000). -/
def run1 (le' : Val → Val → Bool) (v : Nat) (t : Tgt) (s : List Op) : Option Obs :=
  runObsP {} counterMaskModel (henv le') 3000 [] (rootIO t v [s] [] (.join [0]))

/-- The specified summary of a spec run. -/
def specSummary (blocked : Bool) : Summary := if blocked then .blocked else .done (.succeeded .unit)

/-- `true` if the run of `s` with variant `v` stops and differs from `dqSpecRun`. -/
def dqSeqBad (v : Nat) (t : Tgt) (s : List Op) : Bool :=
  match run1 le v t s with
  | some o => !(events o.out == (dqSpecRun (capOf t) [] s).1 && o.summary == specSummary (dqSpecRun (capOf t) [] s).2)
  | none => false

/-- `true` if the run of `s` with variant `v` stops and agrees with `dqSpecRun` (a witness). -/
def dqSeqGood (v : Nat) (t : Tgt) (s : List Op) : Bool :=
  match run1 le v t s with
  | some o => events o.out == (dqSpecRun (capOf t) [] s).1 && o.summary == specSummary (dqSpecRun (capOf t) [] s).2
  | none => false

/-- Decidable form of `SeqOp`. -/
def seqOpB : Op → Bool
  | .op (.tryOfferN true l) => l.length ≤ 1
  | _ => true

theorem seqOp_of (s : List Op) (h : s.all seqOpB = true) : ∀ op ∈ s, SeqOp op := by
  intro op hop
  have := List.all_eq_true.mp h op hop
  unfold seqOpB at this
  unfold SeqOp
  split <;> simp_all

theorem dq_breaks (v : Nat) (t : Tgt) (s : List Op) (hk : DqKind t) (hs : s.all seqOpB = true)
    (h : dqSeqBad v t s = true) : ¬ DqSeqSpecV v := by
  intro H
  unfold dqSeqBad at h
  split at h
  · rename_i o hr
    obtain ⟨h1, h2⟩ := H t s hk (seqOp_of s hs) o ⟨3000, [], hr⟩
    simp [h1, h2, specSummary] at h
  · cases h

/-- The `PQueue` analogue of `dqSeqBad` (order `natLe`). -/
def pqSeqBad (v : Nat) (t : Tgt) (s : List Op) : Bool :=
  match run1 le v t s with
  | some o => !(events o.out == (pqSpecRun le (capOf t) [] s).1 && o.summary == specSummary (pqSpecRun le (capOf t) [] s).2)
  | none => false

def pqSeqGood (v : Nat) (t : Tgt) (s : List Op) : Bool :=
  match run1 le v t s with
  | some o => events o.out == (pqSpecRun le (capOf t) [] s).1 && o.summary == specSummary (pqSpecRun le (capOf t) [] s).2
  | none => false

/-- Decidable form of `PqOp`. -/
def pqOpB : Op → Bool
  | .op d => (toP d).isSome
  | .cede => true

theorem pqOp_of (s : List Op) (h : s.all pqOpB = true) : ∀ op ∈ s, PqOp op := by
  intro op hop
  have := List.all_eq_true.mp h op hop
  cases op <;> simp_all [pqOpB, PqOp]

/-- `natLe` is a total order on numbers. -/
def allNats (xs : List Val) : Bool := xs.all fun | .nat _ => true | _ => false

theorem natLe_total (xs : List Val) (h : allNats xs = true) : TotalOrderOn le xs := by
  have hn : ∀ a ∈ xs, ∃ n, a = .nat n := by
    intro a ha
    have := List.all_eq_true.mp h a ha
    cases a <;> simp_all
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha; obtain ⟨n, rfl⟩ := hn a ha; simp [le, CatsEffectInLean.Std.PQueue.natLe]
  · intro a ha b hb; obtain ⟨n, rfl⟩ := hn a ha; obtain ⟨m, rfl⟩ := hn b hb
    simp only [le, CatsEffectInLean.Std.PQueue.natLe, decide_eq_true_eq]; omega
  · intro a ha b hb c hc; obtain ⟨n, rfl⟩ := hn a ha; obtain ⟨m, rfl⟩ := hn b hb; obtain ⟨k, rfl⟩ := hn c hc
    simp only [le, CatsEffectInLean.Std.PQueue.natLe, decide_eq_true_eq]; omega
  · intro a ha b hb; obtain ⟨n, rfl⟩ := hn a ha; obtain ⟨m, rfl⟩ := hn b hb
    simp only [le, CatsEffectInLean.Std.PQueue.natLe, decide_eq_true_eq, Val.nat.injEq]; omega

theorem pq_breaks (v : Nat) (t : Tgt) (s : List Op) (hk : PqKind t) (hs : s.all pqOpB = true)
    (hn : allNats (offersOf s) = true) (h : pqSeqBad v t s = true) : ¬ PqSeqSpecV v := by
  intro H
  unfold pqSeqBad at h
  split at h
  · rename_i o hr
    obtain ⟨h1, h2⟩ := H le t s hk (pqOp_of s hs) (natLe_total _ hn) o ⟨3000, [], hr⟩
    simp [h1, h2, specSummary] at h
  · cases h


/-! ## Concurrent runs: Bool claims and their lemmas -/

/-- A harness run with schedule `cs`, fuel 3000. -/
def runK (le' : Val → Val → Bool) (v : Nat) (t : Tgt) (scripts : List (List Op)) (plan : List (Nat × Nat))
    (mode : Mode) (cs : List PChoice) : Option Obs :=
  runObsP {} counterMaskModel (henv le') 3000 cs (rootIO t v scripts plan mode)

def subMultiB (l₁ l₂ : List Val) : Bool := l₁.all fun x => decide (l₁.count x ≤ l₂.count x)

theorem subMultiB_of (l₁ l₂ : List Val) (h : SubMulti l₁ l₂) : subMultiB l₁ l₂ = true := by
  unfold subMultiB; rw [List.all_eq_true]; intro x hx; simpa using h x hx

def doneB (o : Obs) : Bool := o.summary == .done (.succeeded .unit)

/-- `noLoss` fails on the run. -/
def lossB (o : Option Obs) : Bool :=
  match o with
  | some o => doneB o && !subMultiB (offeredOf o.out) (removedOf o.out)
  | none => false

theorem noLoss_breaks (le' : Val → Val → Bool) (v : Nat) (fam : Tgt → Prop) (t : Tgt) (scripts : List (List Op))
    (plan : List (Nat × Nat)) (cs : List PChoice) (hk : fam t)
    (h : lossB (runK le' v t scripts plan .cancelAll cs) = true) : ¬ NoLossV le' v fam := by
  intro H
  unfold lossB at h
  split at h
  · rename_i o hr
    have hd : o.summary = .done (.succeeded .unit) := by simp_all [doneB]
    have := subMultiB_of _ _ (H t scripts plan hk o ⟨3000, cs, hr⟩ hd)
    simp_all
  · cases h

theorem noLossOps_breaks (le' : Val → Val → Bool) (v : Nat) (fam : Tgt → Prop) (ops : Op → Prop)
    (t : Tgt) (scripts : List (List Op)) (plan : List (Nat × Nat)) (cs : List PChoice) (hk : fam t)
    (hops : ∀ s ∈ scripts, ∀ op ∈ s, ops op)
    (h : lossB (runK le' v t scripts plan .cancelAll cs) = true) : ¬ NoLossOpsV le' v fam ops := by
  intro H
  unfold lossB at h
  split at h
  · rename_i o hr
    have hd : o.summary = .done (.succeeded .unit) := by simp_all [doneB]
    have := subMultiB_of _ _ (H t scripts plan hk hops o ⟨3000, cs, hr⟩ hd)
    simp_all
  · cases h

/-- `noDup` fails on the run. -/
def dupB (scripts : List (List Op)) (o : Option Obs) : Bool :=
  match o with
  | some o => !subMultiB (removedOf o.out) (allOffers scripts)
  | none => false

theorem noDup_breaks (le' : Val → Val → Bool) (v : Nat) (fam : Tgt → Prop) (ops : Op → Prop) (t : Tgt)
    (scripts : List (List Op)) (plan : List (Nat × Nat)) (mode : Mode) (cs : List PChoice) (hk : fam t)
    (hops : ∀ s ∈ scripts, ∀ op ∈ s, ops op)
    (h : dupB scripts (runK le' v t scripts plan mode cs) = true) : ¬ NoDupV le' v fam ops := by
  intro H
  unfold dupB at h
  split at h
  · rename_i o hr
    have := subMultiB_of _ _ (H t scripts plan mode hk hops o ⟨3000, cs, hr⟩)
    simp_all
  · cases h

/-- `noDeadlock` fails on the run (it stops, not `Succeeded(())`). -/
def deadB (o : Option Obs) : Bool :=
  match o with
  | some o => !doneB o
  | none => false

theorem noDeadlock_breaks (le' : Val → Val → Bool) (v : Nat) (fam : Tgt → Prop) (ops : Op → Prop) (t : Tgt)
    (scripts : List (List Op)) (plan : List (Nat × Nat)) (cs : List PChoice) (hk : fam t)
    (hops : ∀ s ∈ scripts, ∀ op ∈ s, ops op)
    (h : deadB (runK le' v t scripts plan .cancelAll cs) = true) : ¬ NoDeadlockV le' v fam ops := by
  intro H
  unfold deadB at h
  split at h
  · rename_i o hr
    have := H t scripts plan hk hops o ⟨3000, cs, hr⟩
    simp_all [doneB]
  · cases h

/-- Decidable form of `QueueOp`. -/
def queueOpB : Op → Bool
  | .op (.offer false _) | .op (.tryOffer false _) | .op (.take false) | .op (.tryTake false) | .op .size
  | .cede => true
  | _ => false

theorem queueOp_of (scripts : List (List Op)) (h : scripts.all (·.all queueOpB) = true) :
    ∀ s ∈ scripts, ∀ op ∈ s, QueueOp op := by
  intro s hs op hop
  have := List.all_eq_true.mp (List.all_eq_true.mp h s hs) op hop
  unfold queueOpB at this
  unfold QueueOp
  split at this <;> simp_all

/-- `fifo` fails on the run for consumer `c` and script `s` (index `j`). -/
def fifoBadB (scripts : List (List Op)) (c : Option Nat) (j : Nat) (o : Option Obs) : Bool :=
  match o, scripts[j]? with
  | some o, some s => !((removedBy o.out c).filter (· ∈ offersOf s)).isSublist (offersOf s)
  | _, _ => false

theorem fifo_breaks (le' : Val → Val → Bool) (v : Nat) (fam : Tgt → Prop) (t : Tgt) (scripts : List (List Op))
    (plan : List (Nat × Nat)) (cs : List PChoice) (c : Option Nat) (j : Nat) (hk : fam t)
    (hq : scripts.all (·.all queueOpB) = true) (hn : (allOffers scripts).Nodup)
    (h : fifoBadB scripts c j (runK le' v t scripts plan .cancelAll cs) = true) : ¬ FifoV le' v fam := by
  intro H
  unfold fifoBadB at h
  split at h
  · rename_i o s hr hs
    have := H t scripts plan hk (queueOp_of scripts hq) hn o ⟨3000, cs, hr⟩ c s (List.mem_of_getElem? hs)
    rw [List.isSublist_iff_sublist.mpr this] at h
    cases h
  · cases h

/-- The claim of `takerLiveness` on one run (Bool). -/
def liveOkB (scripts : List (List Op)) (plan : List (Nat × Nat)) (o : Obs) : Bool :=
  (doneB o && (takers scripts).all (fun i => !(plan.all (fun p => p.2 != i)) ||
      (events o.out).any (fun e => e.1 == evJoined && e.2.1 == i && match e.2.2 with | .ocSucceeded _ => true | _ => false))) ||
  (o.summary == .blocked && subMultiB (offeredOf o.out) (removedOf o.out) && subMultiB (startedOf o.out) (offeredOf o.out))

theorem liveOkB_of (scripts : List (List Op)) (plan : List (Nat × Nat)) (o : Obs)
    (h : (o.summary = .done (.succeeded .unit) ∧ JoinsSucceeded o.out (takers scripts) plan) ∨ QuietBlock o) :
    liveOkB scripts plan o = true := by
  unfold liveOkB
  rcases h with ⟨hd, hj⟩ | ⟨hb, h1, h2⟩
  · simp only [doneB, hd, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, List.all_eq_true]
    left
    intro i hi
    by_cases hp : ∀ p ∈ plan, p.2 ≠ i
    · obtain ⟨w, hw⟩ := hj i hi hp
      simp only [List.any_eq_true]
      right
      exact ⟨_, hw, by simp [evJoined]⟩
    · simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.all_eq_false]
      left
      obtain ⟨p, hp⟩ := Classical.not_forall.mp hp
      obtain ⟨hp1, hp2⟩ := Classical.not_imp.mp hp
      exact ⟨p, hp1, by simp [Classical.not_not.mp hp2]⟩
  · simp only [Bool.or_eq_true]
    right
    simp [hb, subMultiB_of _ _ h1, subMultiB_of _ _ h2]

/-- Decidable forms of `producer`, `consumer`. -/
def producerB (s : List Op) : Bool := s.all fun | .op (.offer _ _) => true | _ => false
def consumerB (s : List Op) : Bool := s.all fun | .op (.take _) => true | _ => false

theorem producer_of (s : List Op) (h : producerB s = true) : producer s := by
  intro op hop
  have := List.all_eq_true.mp h op hop
  split at this
  · exact ⟨_, _, rfl⟩
  · cases this

theorem consumer_of (s : List Op) (h : consumerB s = true) : consumer s := by
  intro op hop
  have := List.all_eq_true.mp h op hop
  split at this
  · exact ⟨_, rfl⟩
  · cases this

theorem live_breaks (le' : Val → Val → Bool) (v : Nat) (fam : Tgt → Prop) (ops : Op → Prop) (t : Tgt)
    (scripts : List (List Op)) (plan : List (Nat × Nat)) (cs : List PChoice) (hk : fam t)
    (hs : ∀ s ∈ scripts, (producerB s || consumerB s) = true ∧ ∀ op ∈ s, ops op)
    (hp : plan.all (fun p => match scripts[p.2]? with | some s => consumerB s | none => true) = true)
    (h : (match runK le' v t scripts plan (.join (takers scripts)) cs with
          | some o => !liveOkB scripts plan o | none => false) = true) :
    ¬ TakerLivenessV le' v fam ops := by
  intro H
  split at h
  · rename_i o hr
    have hs' : ∀ s ∈ scripts, (producer s ∨ consumer s) ∧ ∀ op ∈ s, ops op := by
      intro s hm
      obtain ⟨h1, h2⟩ := hs s hm
      refine ⟨?_, h2⟩
      rcases Bool.or_eq_true _ _ ▸ h1 with h1 | h1
      · exact .inl (producer_of s h1)
      · exact .inr (consumer_of s h1)
    have hp' : ∀ p ∈ plan, ∀ s, scripts[p.2]? = some s → consumer s := by
      intro p hpm s hsm
      have := List.all_eq_true.mp hp p hpm
      rw [hsm] at this
      exact consumer_of s this
    have := liveOkB_of scripts plan o (H t scripts plan hk hs' hp' o ⟨3000, cs, hr⟩)
    simp_all
  · cases h

/-! ## The battery scripts -/

def nv (k : Nat) : Val := .nat k

/-- Every dequeue operation once, each observable (bounded(10) and unbounded). -/
def dqAllScript : List Op :=
  [.op (.offer false (nv 1)), .op (.offer true (nv 2)), .op (.tryOffer false (nv 3)), .op (.tryOffer true (nv 4)),
   .op (.take true), .op (.take false), .op .reverse, .op (.tryTake true), .op (.tryTake false), .op .size,
   .op (.tryOfferN false [nv 5, nv 6]), .op (.tryOfferN true [nv 7]), .op (.tryTakeN true 1),
   .op (.tryTakeN false 1), .op .size]

/-- Every priority queue operation once, each observable. -/
def pqAllScript : List Op :=
  [.op (.offer false (nv 5)), .op (.offer false (nv 2)), .op (.tryOffer false (nv 7)), .op (.take false),
   .op (.tryTake false), .op .size, .op (.tryOfferN false [nv 4, nv 9]), .op (.tryTakeN false 1),
   .op (.tryTakeN false 1), .op .size]

end CatsEffectInLean.Proofs.Phase7.Dequeue
