import CatsEffectInLean.Proofs.Phase8.MChain

/-!
# Family chains: positions that survive the other fiber (Phase 8 batch 8.9, track Q4)

The frame problem of the two-fiber Queue harness (raw note
`2026-12-15-phase8-track-q3-notes.md`): a fiber can be preempted at any position of its run,
and the other fiber then changes the shared part of the world (the fiber table, the resume tag,
the callbacks on the entry, the heap fields `conts`, `handles`, `ready`, `trace`). An `MChain`
(`MChain.lean`) is proven for one free frame, but its middle states are hidden, so a middle state
with a changed frame is not known to be on any chain.

A family chain (`FChain`) makes every middle state a *family*: a function of a frame `w : W`.
Each step holds for every frame that meets a precondition `P` (the facts that the steps read,
for example `H.conts[c]? = some cell`). Each family on the way meets a predicate `Tr`; the
instances below (`TrC`, `TrR`, `TrP`, `TrA`) say that the family is *transparent*: the family at
a changed frame is the old state with the changed shared fields. So a state where the other fiber
changed the shared fields is the same family at another frame: it is again a position.

The frames:

* `CFr` (the child of the harness): resume tag, callbacks of the entry, fiber table, heap; the
  child owns the heap fields `refs`, `out`, `deferreds` (`ownC`);
* `RFr` (the root while the child is live): resume tag, the root's and the child's table
  entries, heap; the root owns no heap field then;
* `PFr` (the root after the child is done): resume tag and the ready list (the root owns the
  rest of the heap and the fiber table);
* `AFr` (the root before the child exists): resume tag and the one-entry fiber table.

The tactic `fsym_run` (`FamSymRun.lean`) proves an `FChain` with the symbolic run of
`msym_run`, and each `Tr` by definitional unfolding.
-/

namespace CatsEffectInLean.Proofs.Phase8.FamChain

open CatsEffectInLean.Model
open CatsEffectInLean.Proofs.Phase8.SingleFiber (LState)
open CatsEffectInLean.Proofs.Phase8.MultiFiber (MStep)

section
variable {M : Type} (cfg : Config) (mm : MaskModel M) (env : UserEnv) {W : Type}

/-- A chain of families: each family (not the last) meets `Tr`, and for every frame `w` with
`P w` one run-loop iteration goes from the family at `w` to the next family at `w`. -/
inductive FChain (Tr : (W → LState M) → Prop) (P : W → Prop) : (W → LState M) → (W → LState M) → Prop
  | refl (F : W → LState M) : FChain Tr P F F
  | step (F F' G : W → LState M) : Tr F → (∀ w, P w → MStep cfg mm env (F w) (F' w)) →
      FChain Tr P F' G → FChain Tr P F G

/-- `U` is on the family chain from `S` to `T`. -/
inductive OnF (Tr : (W → LState M) → Prop) (P : W → Prop) :
    (W → LState M) → (W → LState M) → (W → LState M) → Prop
  | here (S T : W → LState M) : FChain cfg mm env Tr P S T → OnF Tr P S S T
  | later (S S' U T : W → LState M) : Tr S → (∀ w, P w → MStep cfg mm env (S w) (S' w)) →
      OnF Tr P S' U T → OnF Tr P S U T

variable {cfg mm env} {Tr : (W → LState M) → Prop} {P : W → Prop}

theorem FChain.trans {S T U : W → LState M} (h1 : FChain cfg mm env Tr P S T)
    (h2 : FChain cfg mm env Tr P T U) : FChain cfg mm env Tr P S U := by
  induction h1 with
  | refl => exact h2
  | step F F' G ht hs _ ih => exact .step F F' U ht hs (ih h2)

theorem onF_chain {S U T : W → LState M} (h : OnF cfg mm env Tr P S U T) : FChain cfg mm env Tr P U T := by
  induction h with
  | here _ _ h => exact h
  | later _ _ _ _ _ _ _ ih => exact ih

/-- A family on a chain is the end, or it meets `Tr` and steps to a family on the same chain. -/
theorem onF_next {S U T : W → LState M} (h : OnF cfg mm env Tr P S U T) :
    U = T ∨ (Tr U ∧ ∃ U', (∀ w, P w → MStep cfg mm env (U w) (U' w)) ∧ OnF cfg mm env Tr P S U' T) := by
  induction h with
  | here S T hc =>
    cases hc with
    | refl => exact Or.inl rfl
    | step _ S' _ ht hs hr => exact Or.inr ⟨ht, S', hs, .later S S' S' T ht hs (.here S' T hr)⟩
  | later S S' U T ht hs _ ih =>
    rcases ih with rfl | ⟨htu, U', hu, hc⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨htu, U', hu, .later S S' U' T ht hs hc⟩

theorem onF_start {S T : W → LState M} (h : FChain cfg mm env Tr P S T) : OnF cfg mm env Tr P S S T :=
  .here S T h

theorem onF_end {S T : W → LState M} (h : FChain cfg mm env Tr P S T) : OnF cfg mm env Tr P S T T := by
  induction h with
  | refl F => exact .here F F (.refl F)
  | step F F' G ht hs _ ih => exact .later F F' G G ht hs ih

/-- Chains with a weaker precondition and a weaker family predicate. -/
theorem FChain.mono {Tr' : (W → LState M) → Prop} {P' : W → Prop} (hT : ∀ F, Tr F → Tr' F)
    (hP : ∀ w, P' w → P w) {S T : W → LState M} (h : FChain cfg mm env Tr P S T) :
    FChain cfg mm env Tr' P' S T := by
  induction h with
  | refl F => exact .refl F
  | step F F' G ht hs _ ih => exact .step F F' G (hT F ht) (fun w hw => hs w (hP w hw)) ih

/-- A chain to a family `T` is a chain to every family equal to `T` (the end state of a run is
a kernel normal form; the target is usually stated with `scriptIO`). -/
theorem FChain.of_eq {S T T' : W → LState M} (h : FChain cfg mm env Tr P S T) (e : T = T') :
    FChain cfg mm env Tr P S T' := e ▸ h

/-- A chain of families gives an `MChain` at each frame with `P`. -/
theorem FChain.mchain {S T : W → LState M} (h : FChain cfg mm env Tr P S T) (w : W) (hw : P w) :
    MChain.MChain cfg mm env (S w) (T w) := by
  induction h with
  | refl F => exact .refl _
  | step F F' G _ hs _ ih => exact .step _ _ _ (hs w hw) ih

end

/-! ## Frames and transparency -/

section
variable {M : Type}

/-- The frame of the child: resume tag, callbacks of the entry, fiber table, heap. -/
structure CFr (M : Type) where
  rt : ResumeTag
  cbs : List (Nat × OutcomeCb)
  fs : List (Fiber M)
  H : Heap

/-- The heap fields that the child owns (`refs`, `out`, `deferreds`) from `A`, the rest from `B`. -/
def ownC (A B : Heap) : Heap := { B with refs := A.refs, out := A.out, deferreds := A.deferreds }

/-- The state `s` with the shared part of the child frame `φ`. -/
def setC (s : LState M) (φ : CFr M) : LState M :=
  ({ fib := { s.1.fib with resumeTag := φ.rt, callbacks := φ.cbs }, heap := ownC s.1.heap φ.H, fibers := φ.fs },
    s.2)

/-- The entry facts of a running family of fiber `i`: no `resumeIO`, id `i`, no outcome. -/
def EntryOK (i : Nat) {W : Type} (F : W → LState M) : Prop :=
  ∀ w, (F w).1.fib.resumeIO = none ∧ (F w).1.fib.id = i ∧ (F w).1.fib.outcome = none

/-- A transparent child family. -/
def TrC (F : CFr M → LState M) : Prop :=
  (∀ φ φ' : CFr M, F ⟨φ'.rt, φ'.cbs, φ'.fs, ownC φ.H φ'.H⟩ = setC (F φ) φ') ∧ EntryOK 1 F

/-- The frame of the root while the child is live: resume tag, the two table entries, heap. -/
structure RFr (M : Type) where
  rt : ResumeTag
  g : Fiber M
  c : Fiber M
  H : Heap

def setR (s : LState M) (φ : RFr M) : LState M :=
  ({ fib := { s.1.fib with resumeTag := φ.rt }, heap := φ.H, fibers := [φ.g, φ.c] }, s.2)

/-- A transparent root family (child live). -/
def TrR (F : RFr M → LState M) : Prop :=
  (∀ φ φ' : RFr M, F φ' = setR (F φ) φ') ∧ EntryOK 0 F

/-- The frame of the root after the child is done: resume tag and heap (only its `ready` list
is shared). -/
structure PFr where
  rt : ResumeTag
  H : Heap

def setP (s : LState M) (φ : PFr) : LState M :=
  ({ fib := { s.1.fib with resumeTag := φ.rt }, heap := { s.1.heap with ready := φ.H.ready }, fibers := s.1.fibers },
    s.2)

/-- A transparent root family (child done). -/
def TrP (F : PFr → LState M) : Prop :=
  (∀ φ φ' : PFr, F ⟨φ'.rt, { φ.H with ready := φ'.H.ready }⟩ = setP (F φ) φ') ∧ EntryOK 0 F

/-- The frame of the root before the child exists: resume tag and its table entry. -/
structure AFr (M : Type) where
  rt : ResumeTag
  g : Fiber M

def setA (s : LState M) (φ : AFr M) : LState M :=
  ({ fib := { s.1.fib with resumeTag := φ.rt }, heap := s.1.heap, fibers := [φ.g] }, s.2)

/-- A transparent root family (one fiber). -/
def TrA (F : AFr M → LState M) : Prop :=
  (∀ φ φ' : AFr M, F φ' = setA (F φ) φ') ∧ EntryOK 0 F

end

end CatsEffectInLean.Proofs.Phase8.FamChain
