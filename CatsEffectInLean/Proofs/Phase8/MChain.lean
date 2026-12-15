import CatsEffectInLean.Proofs.Phase8.MultiFiber

/-!
# Chains of run-loop iterations of one fiber among several (Phase 8 batch 8.6, track Q)

`MChain s t`: a chain of `MStep`s (`MultiFiber.lean`) from the running state `s` to `t`. An
`MStep` is a single-fiber `Step` without `chkRun`: other fibers, a nonempty ready list and a
resume IO are allowed. So a chain describes the run of one fiber while it holds the run loop,
whatever the other fibers and the heap fields that it does not read hold.

The states of a chain hold free variables (the frame: the other fiber, the heap fields that the
fiber does not own, its resume tag). The tactic `msym_run` (`MSymRun.lean`) proves a chain for
all values of these variables. `goodRes_of_chain` turns a chain into the `step` obligation of a
`MultiFiber.Spec` for every state on the chain.
-/

namespace CatsEffectInLean.Proofs.Phase8.MChain

open CatsEffectInLean.Model
open CatsEffectInLean.Proofs.Phase8.SingleFiber (LState isEndIO yieldX)
open CatsEffectInLean.Proofs.Phase8.MultiFiber (MStep GoodRes goodRes_of_mStep finFibers)

section
variable {M : Type} (cfg : Config) (mm : MaskModel M) (env : UserEnv)

/-- A chain of `MStep`s from `s` to `t`. -/
inductive MChain : LState M → LState M → Prop
  | refl (s : LState M) : MChain s s
  | step (s s' t : LState M) : MStep cfg mm env s s' → MChain s' t → MChain s t

variable {cfg mm env}

theorem MChain.trans {s t u : LState M} (h1 : MChain cfg mm env s t) (h2 : MChain cfg mm env t u) :
    MChain cfg mm env s u := by
  induction h1 with
  | refl => exact h2
  | step s s' t hs _ ih => exact .step s s' u hs (ih h2)

/-- `s` is on a chain to `t`: `s` itself or a later state. -/
inductive OnChain : LState M → LState M → LState M → Prop
  | here (s t : LState M) : MChain cfg mm env s t → OnChain s s t
  | later (s s' u t : LState M) : MStep cfg mm env s s' → OnChain s' u t → OnChain s u t

theorem onChain_chain {s u t : LState M} (h : OnChain (cfg := cfg) (mm := mm) (env := env) s u t) :
    MChain cfg mm env u t := by
  induction h with
  | here _ _ h => exact h
  | later _ _ _ _ _ _ ih => exact ih

/-- A state on a chain is the end, or it has an `MStep` to a state on the same chain. -/
theorem onChain_next {s u t : LState M} (h : OnChain (cfg := cfg) (mm := mm) (env := env) s u t) :
    u = t ∨ ∃ u', MStep cfg mm env u u' ∧ OnChain (cfg := cfg) (mm := mm) (env := env) s u' t := by
  induction h with
  | here s t hc =>
    cases hc with
    | refl => exact Or.inl rfl
    | step _ s' _ hs hr =>
      exact Or.inr ⟨s', hs, .later s s' s' t hs (.here s' t hr)⟩
  | later s s' u t hs _ ih =>
    rcases ih with rfl | ⟨u', hu, hc⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨u', hu, .later s s' u' t hs hc⟩

/-- The start of a chain is on it. -/
theorem onChain_start {s t : LState M} (h : MChain cfg mm env s t) :
    OnChain (cfg := cfg) (mm := mm) (env := env) s s t := .here s t h

end

end CatsEffectInLean.Proofs.Phase8.MChain
