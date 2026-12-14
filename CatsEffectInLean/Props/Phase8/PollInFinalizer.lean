import CatsEffectInLean.Props.Phase6.Bracket

/-!
# `guarantee` and `bracket` finalizers for user code that never applies a `poll` (Phase 8, track E)

CE-0140 (`bugs/CE-0140.yaml`) refutes `Props.Phase6.Bracket.guaranteeFinalizerOnce` and
`bracketReleaseOnce` with user code that applies the `poll` of its `uncancelable` region inside a
finalizer. The rule "if only an exotic input refutes a property, also state it for ordinary
inputs" (`AGENTS.md`): these are the same claims for user code that never applies a `poll`
(no `UnmaskRunLoop` in any program that user code returns, and none in the acquire program). The
library code of the mirror (`bracketFull`, `guarantee`) still applies its own `poll`s.

This class excludes every applied `poll` in user code, also a `poll` in a body (for example
`uncancelable(poll => poll(fa).onCancel(fin))`, a common masked pattern). So it is much smaller
than "no poll inside a finalizer". A syntactic condition on finalizers is not used because it
cannot see a `poll` that a user function called from a finalizer applies later. The middle class
(a `poll` in a body, never in a finalizer) is not stated here; `lake exe bracketsmoke ... bodypoll`
searches it (review batch 21, C5; `wiki/methodology/phase8-search.md`).
-/

namespace CatsEffectInLean.Props.Phase8.PollInFinalizer

open CatsEffectInLean.Model
open CatsEffectInLean.Props.Phase6.Bracket

/-- The program contains an `UnmaskRunLoop` node (an applied `poll`, `IOFiber.scala:564-567`). -/
def hasUnmask : IO → Bool
  | .map a _ | .flatMap a _ | .attempt a | .handleErrorWith a _ | .start a | .evalOn a _ =>
    hasUnmask a
  | .onCancel a fin | .racePair a fin => hasUnmask a || hasUnmask fin
  | .unmaskRunLoop _ _ _ => true
  | _ => false

/-- User code never applies a `poll`: no program it returns contains `UnmaskRunLoop`. -/
def UserNoPoll (u : UserEnv) : Prop :=
  ∀ id arg v p, (u.callV id arg v).out = .prog p → hasUnmask p = false

/-- `guaranteeFinalizerOnce` for user code that never applies a `poll`. -/
def guaranteeFinalizerOnceNoPoll : Prop :=
  ∀ (u : UserEnv) (k q : Nat),
    k % 2 = 0 → q % 2 = 0 → UserNoPoll u →
    WellFormed Bracket.lib [] (henv (.pure .unit) u) (.pure .unit) →
    ∀ o, outcomesP {} counterMaskModel (henv (.pure .unit) u) (harness 1 k q) o →
      (∃ oc, o.summary = .done oc) → count o 1 ≤ 1 ∧ count o 0 ≤ count o 1

/-- `bracketReleaseOnce` for user code and an acquire program that never apply a `poll`. -/
def bracketReleaseOnceNoPoll : Prop :=
  ∀ (u : UserEnv) (a0 : IO) (use rel : Nat),
    use % 2 = 0 → rel % 2 = 0 → UserNoPoll u → hasUnmask a0 = false →
    WellFormed Bracket.lib [] (henv a0 u) a0 →
    ∀ o, outcomesP {} counterMaskModel (henv a0 u) (harness 0 use rel) o →
      (∃ oc, o.summary = .done oc) → count o 1 = count o 0

end CatsEffectInLean.Props.Phase8.PollInFinalizer
