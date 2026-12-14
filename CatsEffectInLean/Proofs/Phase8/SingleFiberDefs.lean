import CatsEffectInLean.Model.Outcomes

/-!
# Runs of one fiber: families of states and FIFO steps (Phase 8 batch 8.3, track P2)

Definitions for the single-fiber schedule lemma (`Proofs/Phase8/SingleFiber.lean`) and for the
symbolic runs of `Proofs/Phase8/SymRun.lean`.

A program that never starts a second fiber has, at each time, one fiber (id 0). A choice of the
preemptive scheduler (`PChoice`) can only do one of these things to it:

* run one run-loop iteration (`pick` while the task runs);
* end the task and put the fiber in the ready list (`preempt`, or the auto-yield of
  `IOFiber.scala:233-238` when the iteration counters run out); the next `pick` resumes it with
  `resumeTag = AutoCedeR` (`IOFiber.scala:1457-1461`) and fresh counters.

The second kind changes only the resume tag of the fiber, the fiber table and the counters of the
run loop. So the states of a run are the states of the FIFO run, with these fields changed.

`LState` is a running state without its counters: the fiber and the heap (`Exec`) and the next
term (`IO`). A `Fam` is a state with the resume tag `rt` and the fiber-table entry `g` as
parameters. `Param S` says that `S` uses them only in these two places (`setRG`). `Step s t`
says that one run-loop iteration of `s` gives `t` for all counters. `RunF S T` is a chain of
`Step`s of families from `S` to `T`.

Track P3 (batch 8.4) adds the `cede` of the one fiber: `CStep s t` says that `s` is at `IO.cede`
and that the resume with `CedeR` (`succeeded((), 0)` on the continuations) gives `t`. With one
fiber the yield puts the fiber in the ready list and the next `pick` resumes it, so a cede is one
more kind of step of a chain (`RunF.cede`).
-/

namespace CatsEffectInLean.Proofs.Phase8.SingleFiber

open CatsEffectInLean.Model

/-- A running state without the counters of the run loop. -/
abbrev LState (M : Type) := Exec M × IO

/-- `true` for `IO.endFiber`. -/
def isEndIO : IO → Bool
  | .endFiber => true
  | _ => false

/-- The state after a yield (or preempt) and the resume of fiber 0: resume tag `rt`, no
`resumeIO`, fiber table `[g]`, empty ready list. -/
def setRG {M : Type} (s : LState M) (rt : ResumeTag) (g : Fiber M) : LState M :=
  ({ fib := { s.1.fib with resumeTag := rt, resumeIO := none },
     heap := { s.1.heap with ready := [] }, fibers := [g] }, s.2)

/-- A state with the resume tag and the fiber-table entry as parameters. -/
abbrev Fam (M : Type) := ResumeTag → Fiber M → LState M

/-- `S` uses its parameters only as the resume tag and the fiber-table entry. -/
def Param {M : Type} (S : Fam M) : Prop :=
  ∀ rt g rt' g', setRG (S rt g) rt' g' = S rt' g'

/-- The checks on a running state that is not at its end: one fiber (id 0, table of length 1),
not canceled, no outcome, empty ready list, no timers, no broken invariant. -/
def chkRun {M : Type} (s : LState M) : Bool :=
  !isEndIO s.2 && !s.1.fib.canceled && s.1.fib.outcome.isNone && s.1.fib.id == 0 &&
    s.1.fibers.length == 1 && s.1.heap.ready.isEmpty && s.1.heap.timers.isEmpty &&
    s.1.heap.broken.isNone && s.1.fib.resumeIO.isNone

section
variable {M : Type} (cfg : Config) (mm : MaskModel M) (env : UserEnv)

/-- One run-loop iteration of `s` gives `t`, for all counters. -/
def Step (s t : LState M) : Prop :=
  chkRun s = true ∧
    ∀ c a nc na, ∃ k, dispatch cfg mm env ⟨s.1, s.2, c, a, false⟩ nc na = .continue ⟨t.1, t.2, k, na, false⟩

/-- A `cede` (`FIB:885-888`) of `s` and the state `t` after the resume with `CedeR`
(`FIB:1453-1455`: `succeeded((), 0)` on the current continuations). The fiber yields, and with one
fiber the next `pick` resumes it (track P3). -/
def CStep (s t : LState M) : Prop :=
  chkRun s = true ∧ s.2 = .cede ∧ succeededK cfg mm env s.1 .unit 0 = (t.1, .io t.2)

/-- A chain of steps of families. Each family on the way (not the last) has `Param`. -/
inductive RunF : Fam M → Fam M → Prop
  | refl (S : Fam M) : RunF S S
  | step (S S' T : Fam M) : Param S → (∀ rt g, Step cfg mm env (S rt g) (S' rt g)) → RunF S' T → RunF S T
  | cede (S S' T : Fam M) : Param S → (∀ rt g, CStep cfg mm env (S rt g) (S' rt g)) → RunF S' T → RunF S T

/-- A nonempty chain of steps from `S` to `T`. -/
def RunF1 (S T : Fam M) : Prop :=
  ∃ S', Param S ∧ (∀ rt g, Step cfg mm env (S rt g) (S' rt g)) ∧ RunF cfg mm env S' T

end

end CatsEffectInLean.Proofs.Phase8.SingleFiber
