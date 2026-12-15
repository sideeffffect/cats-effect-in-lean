import CatsEffectInLean.Proofs.Phase8.SingleFiber

/-!
# The schedule lemma for any number of fibers (Phase 8 batch 8.5, track P4)

`outcomes_of_spec`: every observation in `outcomesP` (all fuel values, all `PChoice` lists)
satisfies `Q`, if the user gives two predicates and proves five obligations about them:

* `run x t`: a good running state (the task of fiber `x.fib.id` runs, next term `t`);
* `idle fs h`: a good world between two tasks (fiber table `fs`, heap `h`, ready list in `h`).

The obligations are about one run-loop iteration (`step`), one `run()` entry (`resume`), one
preemption, the start state and the halt. The lemma does the scheduler part once: `pick` of any
ready task, `preempt` at any iteration, the auto-yield, the end of a task, the halt checks of
`Sched.tick` and `checkBroken`. It does not care how many fibers there are, so it serves the
two-fiber harnesses of the queue family (start one child, then join it), where
`SingleFiber.outcomes_of_good` does not apply.

The scheduler choices only decide which ready task runs next and where a task ends. So the
obligations quantify over the counters of the run loop and over the index of the ready task.
-/

namespace CatsEffectInLean.Proofs.Phase8.MultiFiber

open CatsEffectInLean.Model
open CatsEffectInLean.Proofs.Phase8.SingleFiber (obsOf)

section
variable {M : Type} (cfg : Config) (mm : MaskModel M) (env : UserEnv)

/-- The world after a task ends with exec `x`: `Sched.finish` writes the fiber back. -/
def finFibers (x : Exec M) : List (Fiber M) := x.fibers.set x.fib.id x.fib

/-- A step result is good: the run loop goes on in a good running state, or the task ends in a
good world. A result that stops the run (`fatal`, `uncaught`, `aborted`) is not good. -/
def GoodRes (run : Exec M → IO → Prop) (idle : List (Fiber M) → Heap → Prop) : StepResult M → Prop
  | .continue l => l.pendingCancel = false ∧ l.exec.heap.broken = none ∧ run l.exec l.cur
  | .yielded x | .suspended x | .done _ x => x.heap.broken = none ∧ idle (finFibers x) x.heap
  | .fatal _ _ | .uncaught _ _ | .aborted _ _ => False

/-- The obligations of the lemma. -/
structure Spec (Q : Obs → Prop) (io : IO) where
  /-- A good running state. -/
  run : Exec M → IO → Prop
  /-- A good world between tasks. -/
  idle : List (Fiber M) → Heap → Prop
  /-- The start state (`Sched.init`) is good. -/
  init : idle [Fiber.new mm 0 .unit 0 io (some .root)] { refs := [], ready := [.fiber 0] }
  /-- One iteration of a good running state, for all counters, is good. -/
  step : ∀ x t, run x t → ∀ c a, GoodRes run idle (step cfg mm env true ⟨x, t, c, a, false⟩)
  /-- A preemption of a good running state (not at `EndFiber`) gives a good world. -/
  preempt : ∀ x t, run x t → t ≠ .endFiber →
    idle (finFibers ({ x with fib := { x.fib with resumeTag := .autoCedeR, resumeIO := some t } }.enqueue
      (.fiber x.fib.id)))
      ({ x with fib := { x.fib with resumeTag := .autoCedeR, resumeIO := some t } }.enqueue (.fiber x.fib.id)).heap
  /-- In a good world where the root has no outcome, every ready task is a fiber task whose
  `run()` is good. -/
  resume : ∀ fs h, idle fs h → (fs[0]?).bind (·.outcome) = none → ∀ i (hi : i < h.ready.length),
    ∃ j f, h.ready[i] = .fiber j ∧ fs[j]? = some f ∧
      GoodRes run idle (resume cfg mm env { fib := f, heap := { h with ready := h.ready.eraseIdx i }, fibers := fs })
  /-- A halt in a good world satisfies `Q`: the root is done, or no task is ready. -/
  done : ∀ fs h, idle fs h → ∀ oc, (fs[0]?).bind (·.outcome) = some oc → Q (obsOf (.done oc) h)
  blocked : ∀ fs h, idle fs h → (fs[0]?).bind (·.outcome) = none → h.ready = [] →
    h.timers = [] ∧ Q (obsOf .blocked h)

variable {cfg mm env} {Q : Obs → Prop} {io : IO}

/-- The invariant of the scheduler states. -/
inductive Inv (S : Spec cfg mm env Q io) : Sched M → Prop
  | run (s : Sched M) (l : Loop M) : s.halt = none → s.cur = some l → l.pendingCancel = false →
      l.exec.heap.broken = none → S.run l.exec l.cur → Inv S s
  | idle (s : Sched M) : s.halt = none → s.cur = none → S.idle s.fibers s.heap → Inv S s
  | halted (s : Sched M) : s.halt.isSome → (∀ h, s.halt = some h → Q (obsOf h s.liveHeap)) → Inv S s

theorem inv_after {S : Spec cfg mm env Q io} {s : Sched M} (hh : s.halt = none) {r : StepResult M}
    (hr : GoodRes S.run S.idle r) : Inv S (s.after r).checkBroken.norm := by
  cases r with
  | «continue» l =>
    obtain ⟨hpc, hbr, hrun⟩ := hr
    refine Inv.run _ l ?_ ?_ hpc hbr hrun <;>
      simp [Sched.after, Sched.checkBroken, Sched.liveHeap, hbr, Sched.norm, hh]
  | yielded x | suspended x | done oc x =>
    obtain ⟨hbr, hidle⟩ := hr
    refine Inv.idle _ ?_ ?_ ?_
    · simp [Sched.after, Sched.checkBroken, Sched.liveHeap, Sched.finish, hbr, Sched.norm, hh]
    · simp [Sched.after, Sched.checkBroken, Sched.liveHeap, Sched.finish, hbr, Sched.norm]
    · simpa [Sched.after, Sched.checkBroken, Sched.liveHeap, Sched.finish, hbr, Sched.norm, finFibers] using hidle
  | fatal _ _ | uncaught _ _ | aborted _ _ => exact hr.elim

theorem inv_after' {S : Spec cfg mm env Q io} {s : Sched M} (hh : s.halt = none) {r : StepResult M}
    (hr : GoodRes S.run S.idle r) : Inv S (s.after r).checkBroken := by
  cases r with
  | «continue» l =>
    obtain ⟨hpc, hbr, hrun⟩ := hr
    refine Inv.run _ l ?_ ?_ hpc hbr hrun <;>
      simp [Sched.after, Sched.checkBroken, Sched.liveHeap, hbr, hh]
  | yielded x | suspended x | done oc x =>
    obtain ⟨hbr, hidle⟩ := hr
    refine Inv.idle _ ?_ ?_ ?_
    · simp [Sched.after, Sched.checkBroken, Sched.liveHeap, Sched.finish, hbr, hh]
    · simp [Sched.after, Sched.checkBroken, Sched.liveHeap, Sched.finish, hbr]
    · simpa [Sched.after, Sched.checkBroken, Sched.liveHeap, Sched.finish, hbr, finFibers] using hidle
  | fatal _ _ | uncaught _ _ | aborted _ _ => exact hr.elim

theorem inv_tick (S : Spec cfg mm env Q io) {s : Sched M} (hs : Inv S s) (hh : s.halt = none)
    (c : PChoice) : Inv S (s.tickP cfg mm env c) := by
  cases hs with
  | halted h _ => simp [hh] at h
  | run l _ hcur hpc hbr hrun =>
    obtain ⟨x, t, ci, ai, pc⟩ := l
    simp only at hpc hbr hrun
    subst hpc
    cases c with
    | preempt =>
      by_cases ht : t = .endFiber
      · subst ht
        have : s.tickP cfg mm env .preempt = s := by simp [Sched.tickP, Sched.preemptRun, hcur]
        rw [this]; exact Inv.run s _ hh hcur rfl hbr hrun
      · have hp := S.preempt x t hrun ht
        have e : s.tickP cfg mm env .preempt = s.finish ({ x with fib := { x.fib with
            resumeTag := .autoCedeR, resumeIO := some t } }.enqueue (.fiber x.fib.id)) := by
          cases t <;> first | exact absurd rfl ht | simp [Sched.tickP, Sched.preemptRun, hcur, Loop.flush]
        rw [e]
        refine Inv.idle _ (by simp [Sched.finish, hh]) (by simp [Sched.finish]) ?_
        simpa [Sched.finish, finFibers] using hp
    | pick n =>
      have e : s.tickP cfg mm env (.pick n) =
          (s.after (step cfg mm env true ⟨x, t, ci, ai, false⟩)).checkBroken.norm := by
        simp [Sched.tickP, Sched.tick, hcur]
      rw [e]
      exact inv_after hh (S.step x t hrun ci ai)
  | idle _ hcur hidle =>
    cases c with
    | preempt =>
      have : s.tickP cfg mm env .preempt = s := by simp [Sched.tickP, Sched.preemptRun, hcur]
      rw [this]; exact Inv.idle s hh hcur hidle
    | pick n =>
      cases hoc : (s.fibers[0]?).bind (·.outcome) with
      | some oc =>
        refine Inv.halted _ ?_ ?_
        · simp [Sched.tickP, Sched.tick, hcur, hoc, Sched.stop, hh, Sched.norm]
        · intro h' ho
          simp [Sched.tickP, Sched.tick, hcur, hoc, Sched.stop, hh, Sched.norm] at ho
          subst ho
          simpa [Sched.tickP, Sched.tick, hcur, hoc, Sched.stop, hh, Sched.norm, Sched.liveHeap] using
            S.done _ _ hidle oc hoc
      | none =>
        cases hrd : s.heap.ready with
        | nil =>
          obtain ⟨htm, hq⟩ := S.blocked _ _ hidle hoc hrd
          refine Inv.halted _ ?_ ?_
          · simp [Sched.tickP, Sched.tick, hcur, hoc, hrd, htm, Sched.stop, hh, Sched.norm,
              Nat.not_succ_le_self]
          · intro h' ho
            simp [Sched.tickP, Sched.tick, hcur, hoc, hrd, htm, Sched.stop, hh, Sched.norm,
              Nat.not_succ_le_self] at ho
            subst ho
            simpa [Sched.tickP, Sched.tick, hcur, hoc, hrd, htm, Sched.stop, hh, Sched.norm,
              Sched.liveHeap, Nat.not_succ_le_self] using hq
        | cons t rest =>
          have hlen : 0 < s.heap.ready.length := by simp [hrd]
          let i := n % (t :: rest).length
          have hi : i < s.heap.ready.length := by rw [hrd]; exact Nat.mod_lt _ (by simp)
          obtain ⟨j, f, htj, hfj, hres⟩ := S.resume _ _ hidle hoc i hi
          have hget : (t :: rest)[i]? = some (.fiber j) := by
            rw [← hrd, List.getElem?_eq_getElem hi, htj]
          have key : ∀ s' : Sched M, s'.halt = none → Inv S (s'.after (resume cfg mm env
              { fib := f, heap := { s.heap with ready := s.heap.ready.eraseIdx i }, fibers := s.fibers })).checkBroken.norm :=
            fun s' h' => inv_after h' hres
          simp only [i, List.length_cons] at hget
          simp only [Sched.tickP, Sched.tick, hcur, hoc, Nat.not_succ_le_self, ite_false, hrd, List.length_cons]
          rw [show max 1 (rest.length + 1) = rest.length + 1 from by omega, Nat.mod_mod, hget]
          dsimp only
          simp only [Sched.runTask, hfj]
          simp only [i, hrd] at key
          exact key _ (by simp [hh])


theorem inv_runP (S : Spec cfg mm env Q io) :
    ∀ (fuel : Nat) (cs : List PChoice) (s : Sched M), Inv S s →
      Inv S (runSchedStateP cfg mm env fuel cs s)
  | 0, _, _, hs => hs
  | fuel + 1, cs, s, hs => by
    unfold runSchedStateP
    split
    · exact hs
    · rename_i hh
      exact inv_runP S fuel _ _ (inv_tick S hs hh _)

theorem obs_of_inv {S : Spec cfg mm env Q io} {s : Sched M} (hs : Inv S s) {o : Obs}
    (ho : s.obs = some o) : Q o := by
  unfold Sched.obs at ho
  split at ho
  · rename_i h hh
    split at ho
    · cases ho
      cases hs with
      | run _ hh' => simp [hh'] at hh
      | idle hh' => simp [hh'] at hh
      | halted _ hq => exact hq h hh
    · cases ho
  · cases ho

theorem inv_init (S : Spec cfg mm env Q io) : Inv S (Sched.init mm io : Sched M) :=
  Inv.idle _ rfl rfl S.init

/-- **The schedule lemma for any number of fibers.** If the obligations of `S` hold, every
observation of `io` over all preemptive schedules satisfies `Q`. -/
theorem outcomes_of_spec (S : Spec cfg mm env Q io) : ∀ o, outcomesP cfg mm env io o → Q o := by
  rintro o ⟨fuel, cs, ho⟩
  exact obs_of_inv (inv_runP S fuel cs _ (inv_init S)) ho

/-- Halt form: every halt of a run (any fuel, any `PChoice` list) satisfies `Q` with the live
heap. -/
theorem halts_of_spec (S : Spec cfg mm env Q io) (fuel : Nat) (cs : List PChoice) {h : Summary}
    (hh : (runSchedStateP cfg mm env fuel cs (Sched.init mm io : Sched M)).halt = some h) :
    Q (obsOf h (runSchedStateP cfg mm env fuel cs (Sched.init mm io : Sched M)).liveHeap) := by
  cases inv_runP S fuel cs _ (inv_init S) with
  | run _ hh' => simp [hh'] at hh
  | idle hh' => simp [hh'] at hh
  | halted _ hq => exact hq h hh

end

/-! ## One iteration without the single-fiber checks

`MStep` is `SingleFiber.Step` without `chkRun`: the state is not at `EndFiber`, the fiber is not
canceled, and the dispatch gives `t` for all counters. Other fibers, a nonempty ready list and
a resume IO are allowed. `goodRes_of_mStep` and `goodRes_of_mCStep` reduce `Spec.step` for such a
state to one good running state (or one good world after `cede`) and the good world after an
auto-yield. -/

section
open SingleFiber (isEndIO LState yieldX cedeX)
variable {M : Type} {cfg : Config} {mm : MaskModel M} {env : UserEnv}

/-- One run-loop iteration of `s` gives `t`, for all counters (any number of fibers). -/
def MStep (cfg : Config) (mm : MaskModel M) (env : UserEnv) (s t : LState M) : Prop :=
  isEndIO s.2 = false ∧ s.1.fib.canceled = false ∧
    ∀ c a nc na, ∃ k, dispatch cfg mm env ⟨s.1, s.2, c, a, false⟩ nc na = .continue ⟨t.1, t.2, k, na, false⟩

/-- A `cede` of `s` (any number of fibers): the fiber yields with resume tag `CedeR`. -/
def MCStep (s : LState M) : Prop :=
  s.2 = .cede ∧ s.1.fib.canceled = false

theorem goodRes_of_mStep {run : Exec M → IO → Prop} {idle : List (Fiber M) → Heap → Prop}
    {s t : LState M} (h : MStep cfg mm env s t) (hrun : run t.1 t.2) (hbr : t.1.heap.broken = none)
    (hy : (yieldX s).heap.broken = none ∧ idle (finFibers (yieldX s)) (yieldX s).heap) (c a : Nat) :
    GoodRes run idle (step cfg mm env true ⟨s.1, s.2, c, a, false⟩) := by
  obtain ⟨hend, hcan, hd⟩ := h
  have hsf : shouldFinalize mm s.1.fib = false := by simp [shouldFinalize, hcan]
  unfold step
  split
  · rename_i heq; simp only at heq; simp [heq, isEndIO] at hend
  · simp only [Loop.flush, Bool.false_eq_true, ite_false, ite_self, hsf]
    split
    · split
      · exact hy
      · obtain ⟨k, hk⟩ := hd _ _ _ _; rw [hk]; exact ⟨rfl, hbr, hrun⟩
    · obtain ⟨k, hk⟩ := hd _ _ _ _; rw [hk]; exact ⟨rfl, hbr, hrun⟩

theorem goodRes_of_mCStep {run : Exec M → IO → Prop} {idle : List (Fiber M) → Heap → Prop}
    {s : LState M} (h : MCStep s)
    (hc : (cedeX s).heap.broken = none ∧ idle (finFibers (cedeX s)) (cedeX s).heap)
    (hy : (yieldX s).heap.broken = none ∧ idle (finFibers (yieldX s)) (yieldX s).heap) (c a : Nat) :
    GoodRes run idle (step cfg mm env true ⟨s.1, s.2, c, a, false⟩) := by
  obtain ⟨hcur, hcan⟩ := h
  have hsf : shouldFinalize mm s.1.fib = false := by simp [shouldFinalize, hcan]
  simp only [yieldX, hcur] at hy
  rw [hcur]
  unfold step
  simp only [Loop.flush, Bool.false_eq_true, ite_false, ite_self, hsf]
  split
  · split
    · exact hy
    · exact hc
  · exact hc

omit cfg mm env in
/-- A single-fiber `Step` is an `MStep`. -/
theorem mStep_of_step {cfg : Config} {mm : MaskModel M} {env : UserEnv} {s t : LState M}
    (h : SingleFiber.Step cfg mm env s t) : MStep cfg mm env s t :=
  ⟨(SingleFiber.chkRun_facts h.1).1, (SingleFiber.chkRun_facts h.1).2.1, h.2⟩

end

/-! ## The single-fiber lemma is a special case

Non-vacuity of the obligations (review 23 N1): `sfSpec` builds a `Spec` from the hypotheses of
`SingleFiber.outcomes_of_good`, so every single-fiber proof (for example `std.Semaphore.seqSpec`)
also follows from `outcomes_of_spec`. -/

section
open SingleFiber (Good Param CStep chkRun chkRun_facts initFam TermS yieldX cedeX good_next
  good_broken step_of_Step step_of_CStep set_zero_of_length_one getElem?_zero_of_length_one setRG
  RunF1 Term)
variable {M : Type} {cfg : Config} {mm : MaskModel M} {env : UserEnv}
variable {B : SingleFiber.Fam M → Prop} {Q : Obs → Prop} {io : IO}

/-- The good running states of a single-fiber proof. -/
def sfRun (cfg : Config) (mm : MaskModel M) (env : UserEnv) (B : SingleFiber.Fam M → Prop)
    (Q : Obs → Prop) (x : Exec M) (t : IO) : Prop :=
  ∃ F rt g, Good cfg mm env B Q F ∧ (x, t) = F rt g

/-- The good worlds of a single-fiber proof: the start, a preempted or auto-yielded state, a
state after `cede`, an end state. -/
def sfIdle (cfg : Config) (mm : MaskModel M) (env : UserEnv) (B : SingleFiber.Fam M → Prop)
    (Q : Obs → Prop) (io : IO) (fs : List (Fiber M)) (h : Heap) : Prop :=
  (fs = [Fiber.new mm 0 .unit 0 io (some .root)] ∧ h = { refs := [], ready := [.fiber 0] } ∧
      Good cfg mm env B Q (initFam mm io)) ∨
    (∃ F rt g, Good cfg mm env B Q F ∧ chkRun (F rt g) = true ∧
      fs = [{ (F rt g).1.fib with resumeTag := .autoCedeR, resumeIO := some (F rt g).2 }] ∧
      h = { (F rt g).1.heap with ready := [.fiber 0] }) ∨
    (∃ F F' rt g, Param F ∧ (∀ rt g, CStep cfg mm env (F rt g) (F' rt g)) ∧ Good cfg mm env B Q F' ∧
      chkRun (F rt g) = true ∧
      fs = [{ (F rt g).1.fib with resumeTag := .cedeR }] ∧ h = { (F rt g).1.heap with ready := [.fiber 0] }) ∨
    (∃ x : Exec M, h = x.heap ∧ fs = x.fibers.set 0 x.fib ∧ TermS Q (x, .endFiber))

theorem sf_idle_yield {F : SingleFiber.Fam M} {rt : ResumeTag} {g : Fiber M}
    (hg : Good cfg mm env B Q F) (hck : chkRun (F rt g) = true) :
    (yieldX (F rt g)).heap.broken = none ∧
      sfIdle cfg mm env B Q io (finFibers (yieldX (F rt g))) (yieldX (F rt g)).heap := by
  obtain ⟨-, -, -, hid, hlen, hrd, -, hbr, -⟩ := chkRun_facts hck
  refine ⟨by simpa [yieldX, Exec.enqueue] using hbr, Or.inr (Or.inl ⟨F, rt, g, hg, hck, ?_, ?_⟩)⟩
  · simp only [finFibers, yieldX, Exec.enqueue, hid]
    exact set_zero_of_length_one hlen _
  · simp only [yieldX, Exec.enqueue, hrd, List.nil_append, hid]

theorem sf_idle_cede {F F' : SingleFiber.Fam M} {rt : ResumeTag} {g : Fiber M} (hp : Param F)
    (hs : ∀ rt g, CStep cfg mm env (F rt g) (F' rt g)) (hg : Good cfg mm env B Q F') :
    (cedeX (F rt g)).heap.broken = none ∧
      sfIdle cfg mm env B Q io (finFibers (cedeX (F rt g))) (cedeX (F rt g)).heap := by
  have hck := (hs rt g).1
  obtain ⟨-, -, -, hid, hlen, hrd, -, hbr, -⟩ := chkRun_facts hck
  refine ⟨by simpa [cedeX, Exec.enqueue] using hbr,
    Or.inr (Or.inr (Or.inl ⟨F, F', rt, g, hp, hs, hg, hck, ?_, ?_⟩))⟩
  · simp only [finFibers, cedeX, Exec.enqueue, hid]
    exact set_zero_of_length_one hlen _
  · simp only [cedeX, Exec.enqueue, hrd, List.nil_append, hid]

variable (hB : ∀ S, B S → Term Q S ∨ ∃ T, RunF1 cfg mm env S T ∧ (B T ∨ Term Q T))
include hB

theorem sf_step (x : Exec M) (t : IO) (hr : sfRun cfg mm env B Q x t) (c a : Nat) :
    GoodRes (sfRun cfg mm env B Q) (sfIdle cfg mm env B Q io) (step cfg mm env true ⟨x, t, c, a, false⟩) := by
  obtain ⟨F, rt, g, hg, he⟩ := hr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  rcases good_next hB hg with ⟨F', -, hs, hg'⟩ | ⟨F', hp, hs, hg'⟩ | ht
  · rcases step_of_Step (hs rt g) c a with ⟨k, na, hk⟩ | hy
    · rw [hk]; exact ⟨rfl, good_broken hB hg' rt g, F', rt, g, hg', rfl⟩
    · rw [hy]; exact sf_idle_yield hg (hs rt g).1
  · rcases step_of_CStep (hs rt g) c a with hy | hy
    · rw [hy]; exact sf_idle_cede hp hs hg'
    · rw [hy]; exact sf_idle_yield hg (hs rt g).1
  · obtain ⟨hend, hid, hlen, hbr, hq⟩ := ht rt g
    have hfin : finFibers (F rt g).1 = (F rt g).1.fibers.set 0 (F rt g).1.fib := by
      simp [finFibers, hid]
    cases hoc : (F rt g).1.fib.outcome with
    | some oc =>
      simp only [step, hend, hoc]
      exact ⟨hbr, Or.inr (Or.inr (Or.inr ⟨_, rfl, hfin, rfl, hid, hlen, hbr, hq⟩))⟩
    | none =>
      simp only [step, hend, hoc, Loop.flush, Bool.false_eq_true, ite_false]
      exact ⟨hbr, Or.inr (Or.inr (Or.inr ⟨_, rfl, hfin, rfl, hid, hlen, hbr, hq⟩))⟩

theorem sf_preempt (x : Exec M) (t : IO) (hr : sfRun cfg mm env B Q x t) (ht : t ≠ .endFiber) :
    sfIdle cfg mm env B Q io
      (finFibers ({ x with fib := { x.fib with resumeTag := .autoCedeR, resumeIO := some t } }.enqueue
        (.fiber x.fib.id)))
      ({ x with fib := { x.fib with resumeTag := .autoCedeR, resumeIO := some t } }.enqueue (.fiber x.fib.id)).heap := by
  obtain ⟨F, rt, g, hg, he⟩ := hr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  have hck : chkRun (F rt g) = true := by
    rcases good_next hB hg with ⟨F', -, hs, -⟩ | ⟨F', -, hs, -⟩ | hT
    · exact (hs rt g).1
    · exact (hs rt g).1
    · exact absurd (hT rt g).1 ht
  exact (sf_idle_yield (io := io) hg hck).2

theorem sf_resume (fs : List (Fiber M)) (h : Heap) (hid : sfIdle cfg mm env B Q io fs h)
    (hoc : (fs[0]?).bind (·.outcome) = none) (i : Nat) (hi : i < h.ready.length) :
    ∃ j f, h.ready[i] = .fiber j ∧ fs[j]? = some f ∧
      GoodRes (sfRun cfg mm env B Q) (sfIdle cfg mm env B Q io)
        (resume cfg mm env { fib := f, heap := { h with ready := h.ready.eraseIdx i }, fibers := fs }) := by
  rcases hid with ⟨rfl, rfl, hinit⟩ | ⟨F, rt, g, hg, hck, rfl, rfl⟩ | ⟨F, F', rt, g, hpar, hs, hg, hck, rfl, rfl⟩ |
      ⟨x, rfl, rfl, ht⟩
  · have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    let r : Fiber M := Fiber.new mm 0 .unit 0 io (some .root)
    refine ⟨0, r, rfl, rfl, ?_⟩
    have e : resume cfg mm env { fib := r, heap := { refs := [], ready := [] }, fibers := [r] } =
        .continue ⟨(initFam mm io r.resumeTag r).1, io, cfg.cancelationCheckThreshold,
          cfg.autoYieldThreshold, false⟩ := by
      simp [resume, r, Fiber.new, freshLoop, toStep, initFam]
    simp only [List.eraseIdx_cons_zero]
    rw [e]
    exact ⟨rfl, good_broken hB hinit r.resumeTag r, initFam mm io, r.resumeTag, r, hinit, rfl⟩
  · have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    obtain ⟨-, -, hoc0, -, -, -, -, hbr, -⟩ := chkRun_facts hck
    have hpar : Param F := by
      rcases good_next hB hg with ⟨_, hp, -⟩ | ⟨_, hp, -⟩ | ht
      · exact hp
      · exact hp
      · have h1 := (chkRun_facts hck).1
        rw [(ht rt g).1] at h1
        exact absurd h1 (by decide)
    let f : Fiber M := { (F rt g).1.fib with resumeTag := .autoCedeR, resumeIO := some (F rt g).2 }
    have hst := hpar rt g .autoCedeR f
    refine ⟨0, f, rfl, rfl, ?_⟩
    have e : resume cfg mm env { fib := f, heap := { (F rt g).1.heap with ready := [] }, fibers := [f] } =
        .continue ⟨(F .autoCedeR f).1, (F .autoCedeR f).2, cfg.cancelationCheckThreshold,
          cfg.autoYieldThreshold, false⟩ := by
      rw [← hst]
      simp [resume, freshLoop, toStep, setRG, f]
    simp only [List.eraseIdx_cons_zero]
    rw [e]
    exact ⟨rfl, good_broken hB hg .autoCedeR f, F, .autoCedeR, f, hg, rfl⟩
  · have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    obtain ⟨-, -, -, -, -, -, -, -, hrio⟩ := chkRun_facts hck
    let f : Fiber M := { (F rt g).1.fib with resumeTag := .cedeR }
    have hst := hpar rt g .cedeR f
    obtain ⟨-, -, hsk⟩ := hs .cedeR f
    rw [← hst] at hsk
    refine ⟨0, f, rfl, rfl, ?_⟩
    have e : resume cfg mm env { fib := f, heap := { (F rt g).1.heap with ready := [] }, fibers := [f] } =
        .continue ⟨(F' .cedeR f).1, (F' .cedeR f).2, cfg.cancelationCheckThreshold,
          cfg.autoYieldThreshold, false⟩ := by
      have e : ({ fib := f, heap := { (F rt g).1.heap with ready := [] }, fibers := [f] } : Exec M) =
          (setRG (F rt g) .cedeR f).1 := by simp [setRG, f, hrio]
      rw [e]
      have hr : (setRG (F rt g) .cedeR f).1.fib.resumeTag = .cedeR := rfl
      unfold resume
      rw [hr]
      dsimp only
      unfold freshLoop
      rw [hsk]
      rfl
    simp only [List.eraseIdx_cons_zero]
    rw [e]
    exact ⟨rfl, good_broken hB hg .cedeR f, F', .cedeR, f, hg, rfl⟩
  · obtain ⟨-, hid0, hlen, -, hq⟩ := ht
    have h0 : (x.fibers.set 0 x.fib)[0]? = some x.fib := getElem?_zero_of_length_one hlen _
    rw [h0] at hoc
    simp only [Option.bind_some] at hoc
    simp only [hoc] at hq
    rw [hq.1] at hi
    exact absurd hi (Nat.not_lt_zero _)

omit hB in
theorem sf_done (fs : List (Fiber M)) (h : Heap) (hid : sfIdle cfg mm env B Q io fs h) (oc : Outcome)
    (hoc : (fs[0]?).bind (·.outcome) = some oc) : Q (obsOf (.done oc) h) := by
  rcases hid with ⟨rfl, rfl, -⟩ | ⟨F, rt, g, -, hck, rfl, rfl⟩ | ⟨F, F', rt, g, -, -, -, hck, rfl, rfl⟩ |
      ⟨x, rfl, rfl, ht⟩
  · simp [Fiber.new] at hoc
  · simp [(chkRun_facts hck).2.2.1] at hoc
  · simp [(chkRun_facts hck).2.2.1] at hoc
  · obtain ⟨-, -, hlen, -, hq⟩ := ht
    rw [getElem?_zero_of_length_one hlen] at hoc
    simp only [Option.bind_some] at hoc
    simpa only [hoc] using hq

omit hB in
theorem sf_blocked (fs : List (Fiber M)) (h : Heap) (hid : sfIdle cfg mm env B Q io fs h)
    (hoc : (fs[0]?).bind (·.outcome) = none) (hrd : h.ready = []) :
    h.timers = [] ∧ Q (obsOf .blocked h) := by
  rcases hid with ⟨rfl, rfl, -⟩ | ⟨F, rt, g, -, hck, rfl, rfl⟩ | ⟨F, F', rt, g, -, -, -, hck, rfl, rfl⟩ |
      ⟨x, rfl, rfl, ht⟩
  · simp at hrd
  · simp at hrd
  · simp at hrd
  · obtain ⟨-, -, hlen, -, hq⟩ := ht
    rw [getElem?_zero_of_length_one hlen] at hoc
    simp only [Option.bind_some] at hoc
    simp only [hoc] at hq
    exact ⟨hq.2.1, hq.2.2⟩

/-- The `Spec` of a single-fiber proof. -/
def sfSpec (hinit : Good cfg mm env B Q (initFam mm io)) : Spec cfg mm env Q io where
  run := sfRun cfg mm env B Q
  idle := sfIdle cfg mm env B Q io
  init := Or.inl ⟨rfl, rfl, hinit⟩
  step := sf_step hB
  preempt := sf_preempt hB
  resume := sf_resume hB
  done := sf_done
  blocked := sf_blocked

/-- **Non-vacuity**: `SingleFiber.outcomes_of_good` follows from `outcomes_of_spec`. -/
theorem outcomes_of_good_via_spec (hinit : Good cfg mm env B Q (initFam mm io)) :
    ∀ o, outcomesP cfg mm env io o → Q o :=
  outcomes_of_spec (sfSpec hB hinit)

end

end CatsEffectInLean.Proofs.Phase8.MultiFiber
