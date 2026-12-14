import CatsEffectInLean.Proofs.Phase8.SingleFiberDefs

/-!
# The single-fiber schedule lemma (Phase 8 batch 8.3, track P2)

`outcomes_of_good`: for a program whose run has one fiber only, every observation in
`outcomesP` (all fuel values, all `PChoice` lists, so all preemptions and all auto-yield
positions) satisfies `Q`, if the FIFO run of the fiber, cut into segments of families
(`RunF`, `RunF1`), reaches only end states (`TermS`) that satisfy `Q`.

The proof is an invariant (`Inv`) of the scheduler states of the run:

* `init`: the initial state (`Sched.init`);
* `run`: a task runs a state of a good family, with no pending outside cancel;
* `ready`: between tasks, after a preemption or an auto-yield: the fiber is in the ready list
  with `resumeTag = AutoCedeR` and `resumeIO` = the term of a good family;
* `term`: between tasks, after the task ended at `EndFiber` in an end state (`TermS`);
* `halted`: the run stopped, and its observation (if any) satisfies `Q`.

A family is good (`Good`) if a chain of steps (`RunF`) leads from it to a boundary family (`B`)
or to an end family (`Term`). The user gives, for each boundary family, a nonempty chain to the
next boundary or end (`RunF1`). The scheduler choices change only the resume tag, the fiber
table and the counters of the run loop, and the families take these as parameters (`Param`).
-/

namespace CatsEffectInLean.Proofs.Phase8.SingleFiber

open CatsEffectInLean.Model

/-! ## Facts about one state -/

section
variable {M : Type}

theorem chkRun_facts {s : LState M} (h : chkRun s = true) :
    isEndIO s.2 = false ∧ s.1.fib.canceled = false ∧ s.1.fib.outcome = none ∧ s.1.fib.id = 0 ∧
      s.1.fibers.length = 1 ∧ s.1.heap.ready = [] ∧ s.1.heap.timers = [] ∧ s.1.heap.broken = none ∧
      s.1.fib.resumeIO = none := by
  simp only [chkRun, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none, beq_iff_eq,
    List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

theorem set_zero_of_length_one {α : Type} {l : List α} (h : l.length = 1) (a : α) : l.set 0 a = [a] := by
  match l, h with
  | [_], _ => rfl

theorem getElem?_zero_of_length_one {α : Type} {l : List α} (h : l.length = 1) (a : α) :
    (l.set 0 a)[0]? = some a := by
  rw [set_zero_of_length_one h]; rfl

end

section
variable {M : Type} {cfg : Config} {mm : MaskModel M} {env : UserEnv}

/-- The exec of an auto-yield or a preemption of a running state `s`. -/
def yieldX (s : LState M) : Exec M :=
  { s.1 with fib := { s.1.fib with resumeTag := .autoCedeR, resumeIO := some s.2 } }.enqueue (.fiber s.1.fib.id)

/-- One iteration of a state with a `Step`: the next state, or an auto-yield. -/
theorem step_of_Step {s t : LState M} (h : Step cfg mm env s t) (c a : Nat) :
    (∃ k na, step cfg mm env true ⟨s.1, s.2, c, a, false⟩ = .continue ⟨t.1, t.2, k, na, false⟩) ∨
      step cfg mm env true ⟨s.1, s.2, c, a, false⟩ = .yielded (yieldX s) := by
  obtain ⟨hc, hd⟩ := h
  obtain ⟨hend, hcan, -⟩ := chkRun_facts hc
  have hsf : shouldFinalize mm s.1.fib = false := by simp [shouldFinalize, hcan]
  unfold step
  split
  · rename_i heq; simp only at heq; simp [heq, isEndIO] at hend
  · simp only [Loop.flush, Bool.false_eq_true, ite_false, ite_self, hsf]
    split
    · split
      · exact Or.inr rfl
      · obtain ⟨k, hk⟩ := hd _ _ _ _; exact Or.inl ⟨k, _, hk⟩
    · obtain ⟨k, hk⟩ := hd _ _ _ _; exact Or.inl ⟨k, _, hk⟩

/-- The exec of a `cede` of a running state `s` (`FIB:886-888`). -/
def cedeX (s : LState M) : Exec M :=
  { s.1 with fib := { s.1.fib with resumeTag := .cedeR } }.enqueue (.fiber s.1.fib.id)

/-- One iteration of a state with a `CStep`: the fiber yields, by the `cede` or by an auto-yield. -/
theorem step_of_CStep {s t : LState M} (h : CStep cfg mm env s t) (c a : Nat) :
    step cfg mm env true ⟨s.1, s.2, c, a, false⟩ = .yielded (cedeX s) ∨
      step cfg mm env true ⟨s.1, s.2, c, a, false⟩ = .yielded (yieldX s) := by
  obtain ⟨hc, hcur, -⟩ := h
  obtain ⟨-, hcan, -⟩ := chkRun_facts hc
  have hsf : shouldFinalize mm s.1.fib = false := by simp [shouldFinalize, hcan]
  rw [hcur]
  unfold step
  simp only [Loop.flush, Bool.false_eq_true, ite_false, ite_self, hsf]
  split
  · split
    · exact Or.inr (by simp only [yieldX, hcur])
    · exact Or.inl rfl
  · exact Or.inl rfl
end

/-- The observation of a run that stops with `h` and heap `hp`. -/
def obsOf (h : Summary) (hp : Heap) : Obs :=
  { summary := h, out := hp.out, refs := hp.refs, reports := reportsOf hp.trace }

section
variable {M : Type} (cfg : Config) (mm : MaskModel M) (env : UserEnv)

/-- An end state: `EndFiber`, one fiber (id 0), no broken invariant; with an outcome, the
observation of `done` satisfies `Q`; without one (the fiber waits), nothing else can run and
the observation of `blocked` satisfies `Q`. -/
def TermS (Q : Obs → Prop) (s : LState M) : Prop :=
  s.2 = .endFiber ∧ s.1.fib.id = 0 ∧ s.1.fibers.length = 1 ∧ s.1.heap.broken = none ∧
    match s.1.fib.outcome with
    | some oc => Q (obsOf (.done oc) s.1.heap)
    | none => s.1.heap.ready = [] ∧ s.1.heap.timers = [] ∧ Q (obsOf .blocked s.1.heap)

/-- An end family. (No `Param`: an end state of a completed fiber has resume tag `DoneR` for
every `rt`; an end family is never resumed.) -/
def Term (Q : Obs → Prop) (F : Fam M) : Prop :=
  ∀ rt g, TermS Q (F rt g)

/-- A good family: a chain of steps leads from it to a boundary family or an end family. -/
def Good (B : Fam M → Prop) (Q : Obs → Prop) (F : Fam M) : Prop :=
  ∃ T, RunF cfg mm env F T ∧ (B T ∨ Term Q T)

/-- The running state after the first `pick` of `Sched.init mm io`. -/
def initFam (io : IO) : Fam M := fun rt g =>
  ({ fib := { Fiber.new mm 0 .unit 0 io (some .root) with
        resumeTag := rt, conts := [.runTerminusK], objectState := [], finalizers := [], resumeIO := none },
     heap := { refs := [], ready := [] }, fibers := [g] }, io)

omit cfg mm env in
theorem good_next {cfg : Config} {mm : MaskModel M} {env : UserEnv} {B : Fam M → Prop} {Q : Obs → Prop}
    (hB : ∀ S, B S → Term Q S ∨ ∃ T, RunF1 cfg mm env S T ∧ (B T ∨ Term Q T))
    {F : Fam M} (hF : Good cfg mm env B Q F) :
    (∃ F', Param F ∧ (∀ rt g, Step cfg mm env (F rt g) (F' rt g)) ∧ Good cfg mm env B Q F') ∨
      (∃ F', Param F ∧ (∀ rt g, CStep cfg mm env (F rt g) (F' rt g)) ∧ Good cfg mm env B Q F') ∨
      Term Q F := by
  obtain ⟨T, hr, hT⟩ := hF
  cases hr with
  | refl =>
    rcases hT with hT | hT
    · rcases hB _ hT with h | ⟨T', ⟨S', hp, hs, hr'⟩, hT'⟩
      · exact Or.inr (Or.inr h)
      · exact Or.inl ⟨S', hp, hs, T', hr', hT'⟩
    · exact Or.inr (Or.inr hT)
  | step _ S' _ hp hs hr' => exact Or.inl ⟨S', hp, hs, T, hr', hT⟩
  | cede _ S' _ hp hs hr' => exact Or.inr (Or.inl ⟨S', hp, hs, T, hr', hT⟩)

/-- The invariant of the scheduler states of the run. -/
inductive Inv (B : Fam M → Prop) (Q : Obs → Prop) (io : IO) : Sched M → Prop
  | init : Good cfg mm env B Q (initFam mm io) → Inv B Q io (Sched.init mm io)
  | run (s : Sched M) (l : Loop M) (F : Fam M) (rt : ResumeTag) (g : Fiber M) :
      s.halt = none → s.cur = some l → l.pendingCancel = false → (l.exec, l.cur) = F rt g →
      Good cfg mm env B Q F → Inv B Q io s
  | ready (s : Sched M) (F : Fam M) (rt : ResumeTag) (g : Fiber M) :
      s.halt = none → s.cur = none → Good cfg mm env B Q F → chkRun (F rt g) = true →
      s.fibers = [{ (F rt g).1.fib with resumeTag := .autoCedeR, resumeIO := some (F rt g).2 }] →
      s.heap = { (F rt g).1.heap with ready := [.fiber 0] } → Inv B Q io s
  | cready (s : Sched M) (F F' : Fam M) (rt : ResumeTag) (g : Fiber M) :
      s.halt = none → s.cur = none → Param F → (∀ rt g, CStep cfg mm env (F rt g) (F' rt g)) →
      Good cfg mm env B Q F' →
      s.fibers = [{ (F rt g).1.fib with resumeTag := .cedeR }] →
      s.heap = { (F rt g).1.heap with ready := [.fiber 0] } → Inv B Q io s
  | term (s : Sched M) (x : Exec M) :
      s.halt = none → s.cur = none → s.heap = x.heap → s.fibers = x.fibers.set 0 x.fib →
      TermS Q (x, .endFiber) → Inv B Q io s
  | halted (s : Sched M) : s.halt.isSome → (∀ h, s.halt = some h → Q (obsOf h s.liveHeap)) → Inv B Q io s

end

/-! ## The invariant is preserved -/

section
variable {M : Type} {cfg : Config} {mm : MaskModel M} {env : UserEnv}
variable {B : Fam M → Prop} {Q : Obs → Prop} {io : IO}

theorem good_broken
    (hB : ∀ S, B S → Term Q S ∨ ∃ T, RunF1 cfg mm env S T ∧ (B T ∨ Term Q T))
    {F : Fam M} (hF : Good cfg mm env B Q F) (rt : ResumeTag) (g : Fiber M) :
    (F rt g).1.heap.broken = none := by
  rcases good_next hB hF with ⟨F', -, hs, -⟩ | ⟨F', -, hs, -⟩ | ht
  · exact (chkRun_facts (hs rt g).1).2.2.2.2.2.2.2.1
  · exact (chkRun_facts (hs rt g).1).2.2.2.2.2.2.2.1
  · exact (ht rt g).2.2.2.1

theorem inv_ready_of_yield {s : Sched M} {F : Fam M} {rt : ResumeTag} {g : Fiber M}
    (hh : s.halt = none) (hg : Good cfg mm env B Q F) (hck : chkRun (F rt g) = true) :
    Inv cfg mm env B Q io (s.finish (yieldX (F rt g))) := by
  obtain ⟨-, -, -, hid, hlen, hrd, -⟩ := chkRun_facts hck
  refine Inv.ready _ F rt g hh rfl hg hck ?_ ?_
  · simp only [Sched.finish, yieldX, Exec.enqueue, hid]
    exact set_zero_of_length_one hlen _
  · simp only [Sched.finish, yieldX, Exec.enqueue, hrd, List.nil_append, hid]

theorem inv_ready_of_yield_norm {s : Sched M} {F : Fam M} {rt : ResumeTag} {g : Fiber M}
    (hh : s.halt = none) (hg : Good cfg mm env B Q F) (hck : chkRun (F rt g) = true) :
    Inv cfg mm env B Q io (s.finish (yieldX (F rt g))).norm := by
  obtain ⟨-, -, -, hid, hlen, hrd, -⟩ := chkRun_facts hck
  refine Inv.ready _ F rt g hh rfl hg hck ?_ ?_
  · simp only [Sched.norm, Sched.finish, yieldX, Exec.enqueue, hid]
    exact set_zero_of_length_one hlen _
  · simp only [Sched.norm, Sched.finish, yieldX, Exec.enqueue, hrd, List.nil_append, hid]

theorem inv_cready_of_yield_norm {s : Sched M} {F F' : Fam M} {rt : ResumeTag} {g : Fiber M}
    (hh : s.halt = none) (hp : Param F) (hs : ∀ rt g, CStep cfg mm env (F rt g) (F' rt g))
    (hg : Good cfg mm env B Q F') (hck : chkRun (F rt g) = true) :
    Inv cfg mm env B Q io (s.finish (cedeX (F rt g))).norm := by
  obtain ⟨-, -, -, hid, hlen, hrd, -⟩ := chkRun_facts hck
  refine Inv.cready _ F F' rt g hh rfl hp hs hg ?_ ?_
  · simp only [Sched.norm, Sched.finish, cedeX, Exec.enqueue, hid]
    exact set_zero_of_length_one hlen _
  · simp only [Sched.norm, Sched.finish, cedeX, Exec.enqueue, hrd, List.nil_append, hid]

theorem inv_run_tick
    (hB : ∀ S, B S → Term Q S ∨ ∃ T, RunF1 cfg mm env S T ∧ (B T ∨ Term Q T))
    {s : Sched M} {F : Fam M} {rt : ResumeTag} {g : Fiber M} {ci ai : Nat}
    (hh : s.halt = none) (hcur : s.cur = some ⟨(F rt g).1, (F rt g).2, ci, ai, false⟩)
    (hg : Good cfg mm env B Q F) (c : PChoice) : Inv cfg mm env B Q io (s.tickP cfg mm env c) := by
  rcases good_next hB hg with ⟨F', -, hs, hg'⟩ | ⟨F', hp, hs, hg'⟩ | ht
  · have hck := (hs rt g).1
    have hend := (chkRun_facts hck).1
    have hbr := (chkRun_facts hck).2.2.2.2.2.2.2.1
    cases c with
    | preempt =>
      have : s.tickP cfg mm env .preempt = s.finish (yieldX (F rt g)) := by
        simp only [Sched.tickP, Sched.preemptRun, hcur, Loop.flush, Bool.false_eq_true, ite_false]
        split
        · rename_i heq; simp [heq, isEndIO] at hend
        · rfl
      rw [this]; exact inv_ready_of_yield hh hg hck
    | pick n =>
      rcases step_of_Step (hs rt g) ci ai with ⟨k, na, hk⟩ | hy
      · refine Inv.run _ ⟨(F' rt g).1, (F' rt g).2, k, na, false⟩ F' rt g ?_ ?_ rfl rfl hg'
        · simp [Sched.tickP, Sched.tick, hcur, hk, Sched.after, Sched.checkBroken, Sched.liveHeap,
            good_broken hB hg' rt g, Sched.norm, hh]
        · simp [Sched.tickP, Sched.tick, hcur, hk, Sched.after, Sched.checkBroken, Sched.liveHeap,
            good_broken hB hg' rt g, Sched.norm]
      · have : s.tickP cfg mm env (.pick n) = (s.finish (yieldX (F rt g))).norm := by
          simp [Sched.tickP, Sched.tick, hcur, hy, Sched.after, Sched.checkBroken, Sched.liveHeap,
            Sched.finish, yieldX, Exec.enqueue, hbr]
        rw [this]; exact inv_ready_of_yield_norm hh hg hck
  · have hck := (hs rt g).1
    have hend := (chkRun_facts hck).1
    have hbr := (chkRun_facts hck).2.2.2.2.2.2.2.1
    cases c with
    | preempt =>
      have : s.tickP cfg mm env .preempt = s.finish (yieldX (F rt g)) := by
        simp only [Sched.tickP, Sched.preemptRun, hcur, Loop.flush, Bool.false_eq_true, ite_false]
        split
        · rename_i heq; simp [heq, isEndIO] at hend
        · rfl
      rw [this]; exact inv_ready_of_yield hh hg hck
    | pick n =>
      rcases step_of_CStep (hs rt g) ci ai with hy | hy
      · have : s.tickP cfg mm env (.pick n) = (s.finish (cedeX (F rt g))).norm := by
          simp [Sched.tickP, Sched.tick, hcur, hy, Sched.after, Sched.checkBroken, Sched.liveHeap,
            Sched.finish, cedeX, Exec.enqueue, hbr]
        rw [this]; exact inv_cready_of_yield_norm hh hp hs hg' hck
      · have : s.tickP cfg mm env (.pick n) = (s.finish (yieldX (F rt g))).norm := by
          simp [Sched.tickP, Sched.tick, hcur, hy, Sched.after, Sched.checkBroken, Sched.liveHeap,
            Sched.finish, yieldX, Exec.enqueue, hbr]
        rw [this]; exact inv_ready_of_yield_norm hh hg hck
  · obtain ⟨hend, hid, hlen, hbr, hq⟩ := ht rt g
    cases c with
    | preempt =>
      have : s.tickP cfg mm env .preempt = s := by
        simp [Sched.tickP, Sched.preemptRun, hcur, hend]
      rw [this]; exact Inv.run s _ F rt g hh hcur rfl rfl hg
    | pick n =>
      refine Inv.term _ (F rt g).1 ?_ ?_ ?_ ?_ ⟨rfl, hid, hlen, hbr, hq⟩
      · cases hoc : (F rt g).1.fib.outcome <;>
          simp [Sched.tickP, Sched.tick, hcur, hend, hoc, step, Sched.after, Sched.checkBroken,
            Sched.liveHeap, Sched.finish, Loop.flush, hbr, Sched.norm, hh]
      · cases hoc : (F rt g).1.fib.outcome <;>
          simp [Sched.tickP, Sched.tick, hcur, hend, hoc, step, Sched.after, Sched.checkBroken,
            Sched.liveHeap, Sched.finish, Loop.flush, hbr, Sched.norm]
      · cases hoc : (F rt g).1.fib.outcome <;>
          simp [Sched.tickP, Sched.tick, hcur, hend, hoc, step, Sched.after, Sched.checkBroken,
            Sched.liveHeap, Sched.finish, Loop.flush, hbr, Sched.norm]
      · cases hoc : (F rt g).1.fib.outcome <;>
          simp [Sched.tickP, Sched.tick, hcur, hend, hoc, step, Sched.after, Sched.checkBroken,
            Sched.liveHeap, Sched.finish, Loop.flush, hbr, Sched.norm, hid]

theorem inv_term_tick {s : Sched M} {x : Exec M} (hh : s.halt = none) (hcur : s.cur = none)
    (hheap : s.heap = x.heap) (hf : s.fibers = x.fibers.set 0 x.fib) (ht : TermS Q (x, .endFiber))
    (c : PChoice) : Inv cfg mm env B Q io (s.tickP cfg mm env c) := by
  obtain ⟨-, hid, hlen, hbr, hq⟩ := ht
  cases c with
  | preempt =>
    have : s.tickP cfg mm env .preempt = s := by simp [Sched.tickP, Sched.preemptRun, hcur]
    rw [this]; exact Inv.term s x hh hcur hheap hf ⟨rfl, hid, hlen, hbr, hq⟩
  | pick n =>
    have h0 : s.fibers[0]? = some x.fib := by rw [hf]; exact getElem?_zero_of_length_one hlen _
    simp only at hq
    cases hoc : x.fib.outcome with
    | some oc =>
      rw [hoc] at hq
      refine Inv.halted _ ?_ ?_
      · simp [Sched.tickP, Sched.tick, hcur, h0, hoc, Sched.stop, hh, Sched.norm]
      · intro h' ho
        simp [Sched.tickP, Sched.tick, hcur, h0, hoc, Sched.stop, hh, Sched.norm] at ho
        subst ho
        simpa [Sched.tickP, Sched.tick, hcur, h0, hoc, Sched.stop, hh, Sched.norm, Sched.liveHeap, hheap] using hq
    | none =>
      rw [hoc] at hq
      obtain ⟨hrd, htm, hq⟩ := hq
      refine Inv.halted _ ?_ ?_
      · simp [Sched.tickP, Sched.tick, hcur, h0, hoc, Sched.stop, hh, Sched.norm, hheap, hrd, htm, Nat.not_succ_le_self]
      · intro h' ho
        simp [Sched.tickP, Sched.tick, hcur, h0, hoc, Sched.stop, hh, Sched.norm, hheap, hrd, htm,
          Nat.not_succ_le_self] at ho
        subst ho
        simpa [Sched.tickP, Sched.tick, hcur, h0, hoc, Sched.stop, hh, Sched.norm, Sched.liveHeap, hheap, hrd,
          htm, Nat.not_succ_le_self] using hq

theorem inv_ready_tick
    (hB : ∀ S, B S → Term Q S ∨ ∃ T, RunF1 cfg mm env S T ∧ (B T ∨ Term Q T))
    {s : Sched M} {F : Fam M} {rt : ResumeTag} {g : Fiber M}
    (hh : s.halt = none) (hcur : s.cur = none) (hg : Good cfg mm env B Q F) (hck : chkRun (F rt g) = true)
    (hf : s.fibers = [{ (F rt g).1.fib with resumeTag := .autoCedeR, resumeIO := some (F rt g).2 }])
    (hheap : s.heap = { (F rt g).1.heap with ready := [.fiber 0] })
    (c : PChoice) : Inv cfg mm env B Q io (s.tickP cfg mm env c) := by
  obtain ⟨-, -, hoc, -, -, -, -, hbr, -⟩ := chkRun_facts hck
  have hpar : Param F := by
    rcases good_next hB hg with ⟨_, hp, -⟩ | ⟨_, hp, -⟩ | ht
    · exact hp
    · exact hp
    · -- an end family is at `EndFiber`; a running one is not
      have h1 := (chkRun_facts hck).1
      rw [(ht rt g).1] at h1
      exact absurd h1 (by decide)
  cases c with
  | preempt =>
    have : s.tickP cfg mm env .preempt = s := by simp [Sched.tickP, Sched.preemptRun, hcur]
    rw [this]; exact Inv.ready s F rt g hh hcur hg hck hf hheap
  | pick n =>
    let f : Fiber M := { (F rt g).1.fib with resumeTag := .autoCedeR, resumeIO := some (F rt g).2 }
    have hst := hpar rt g .autoCedeR f
    refine Inv.run _ ⟨(F .autoCedeR f).1, (F .autoCedeR f).2, cfg.cancelationCheckThreshold,
      cfg.autoYieldThreshold, false⟩ F .autoCedeR f ?_ ?_ rfl rfl hg
    · simp [Sched.tickP, Sched.tick, hcur, hf, hheap, hoc, Nat.not_succ_le_self, Nat.mod_one, Sched.runTask, resume,
        freshLoop, toStep, Sched.after, Sched.checkBroken, Sched.liveHeap, hbr, Sched.norm, hh]
    · rw [← hst]
      simp [Sched.tickP, Sched.tick, hcur, hf, hheap, hoc, Nat.not_succ_le_self, Nat.mod_one, Sched.runTask, resume,
        freshLoop, toStep, Sched.after, Sched.checkBroken, Sched.liveHeap, hbr, Sched.norm, hh, setRG, f]

theorem inv_cready_tick
    (hB : ∀ S, B S → Term Q S ∨ ∃ T, RunF1 cfg mm env S T ∧ (B T ∨ Term Q T))
    {s : Sched M} {F F' : Fam M} {rt : ResumeTag} {g : Fiber M}
    (hh : s.halt = none) (hcur : s.cur = none) (hpar : Param F)
    (hs : ∀ rt g, CStep cfg mm env (F rt g) (F' rt g)) (hg : Good cfg mm env B Q F')
    (hf : s.fibers = [{ (F rt g).1.fib with resumeTag := .cedeR }])
    (hheap : s.heap = { (F rt g).1.heap with ready := [.fiber 0] })
    (c : PChoice) : Inv cfg mm env B Q io (s.tickP cfg mm env c) := by
  have hck := (hs rt g).1
  obtain ⟨-, -, hoc, -, -, -, -, hbr, hrio⟩ := chkRun_facts hck
  cases c with
  | preempt =>
    have : s.tickP cfg mm env .preempt = s := by simp [Sched.tickP, Sched.preemptRun, hcur]
    rw [this]; exact Inv.cready s F F' rt g hh hcur hpar hs hg hf hheap
  | pick n =>
    let f : Fiber M := { (F rt g).1.fib with resumeTag := .cedeR }
    have hst := hpar rt g .cedeR f
    obtain ⟨-, -, hsk⟩ := hs .cedeR f
    rw [← hst] at hsk
    have hbr' : (F' .cedeR f).1.heap.broken = none := good_broken hB hg .cedeR f
    have hres : resume cfg mm env { fib := f, heap := { (F rt g).1.heap with ready := [] }, fibers := [f] } =
        .continue ⟨(F' .cedeR f).1, (F' .cedeR f).2, cfg.cancelationCheckThreshold, cfg.autoYieldThreshold, false⟩ := by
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
    have htick : s.tickP cfg mm env (.pick n) =
        ((({ s with heap := { s.heap with ready := [] }, tasks := s.tasks + 1, log := .pick 0 (.fiber 0) :: s.log }).after
          (resume cfg mm env { fib := f, heap := { (F rt g).1.heap with ready := [] }, fibers := [f] })).checkBroken).norm := by
      simp [Sched.tickP, Sched.tick, hcur, hf, hheap, hoc, Nat.not_succ_le_self, Nat.mod_one, Sched.runTask, f]
    refine Inv.run _ ⟨(F' .cedeR f).1, (F' .cedeR f).2, cfg.cancelationCheckThreshold,
      cfg.autoYieldThreshold, false⟩ F' .cedeR f ?_ ?_ rfl rfl hg
    · rw [htick, hres]; simp [Sched.after, Sched.checkBroken, Sched.liveHeap, Sched.norm, hh, hbr']
    · rw [htick, hres]; simp [Sched.after, Sched.checkBroken, Sched.liveHeap, Sched.norm, hbr']

theorem inv_init_tick (hg : Good cfg mm env B Q (initFam mm io)) (c : PChoice) :
    Inv cfg mm env B Q io ((Sched.init mm io : Sched M).tickP cfg mm env c) := by
  cases c with
  | preempt =>
    have : (Sched.init mm io : Sched M).tickP cfg mm env .preempt = Sched.init mm io := by
      simp [Sched.tickP, Sched.preemptRun, Sched.init]
    rw [this]; exact Inv.init hg
  | pick n =>
    let r : Fiber M := Fiber.new mm 0 .unit 0 io (some .root)
    refine Inv.run _ ⟨(initFam mm io r.resumeTag r).1, io, cfg.cancelationCheckThreshold,
      cfg.autoYieldThreshold, false⟩ (initFam mm io) r.resumeTag r ?_ ?_ rfl rfl hg
    · simp [Sched.tickP, Sched.tick, Sched.init, Fiber.new, Nat.not_succ_le_self, Nat.mod_one,
        Sched.runTask, resume, freshLoop, toStep, Sched.after, Sched.checkBroken, Sched.liveHeap, Sched.norm]
    · simp [Sched.tickP, Sched.tick, Sched.init, Fiber.new, Nat.not_succ_le_self, Nat.mod_one,
        Sched.runTask, resume, freshLoop, toStep, Sched.after, Sched.checkBroken, Sched.liveHeap, Sched.norm,
        initFam, r]

theorem inv_tick
    (hB : ∀ S, B S → Term Q S ∨ ∃ T, RunF1 cfg mm env S T ∧ (B T ∨ Term Q T))
    {s : Sched M} (hs : Inv cfg mm env B Q io s) (hh : s.halt = none) (c : PChoice) :
    Inv cfg mm env B Q io (s.tickP cfg mm env c) := by
  cases hs with
  | init hg => exact inv_init_tick hg c
  | run s l F rt g hh hcur hpc hst hg =>
    obtain ⟨x, cur, ci, ai, pc⟩ := l
    simp only at hpc hst
    subst hpc
    have hx : x = (F rt g).1 := by rw [← hst]
    have hc : cur = (F rt g).2 := by rw [← hst]
    subst hx hc
    exact inv_run_tick hB hh hcur hg c
  | ready s F rt g hh hcur hg hck hf hheap => exact inv_ready_tick hB hh hcur hg hck hf hheap c
  | cready s F F' rt g hh hcur hp hs hg hf hheap => exact inv_cready_tick hB hh hcur hp hs hg hf hheap c
  | term s x hh hcur hheap hf ht => exact inv_term_tick hh hcur hheap hf ht c
  | halted s h _ => simp [hh] at h

theorem inv_runP
    (hB : ∀ S, B S → Term Q S ∨ ∃ T, RunF1 cfg mm env S T ∧ (B T ∨ Term Q T)) :
    ∀ (fuel : Nat) (cs : List PChoice) (s : Sched M), Inv cfg mm env B Q io s →
      Inv cfg mm env B Q io (runSchedStateP cfg mm env fuel cs s)
  | 0, _, _, hs => hs
  | fuel + 1, cs, s, hs => by
    unfold runSchedStateP
    split
    · exact hs
    · rename_i hh
      exact inv_runP hB fuel _ _ (inv_tick hB hs hh _)

theorem halt_of_inv {s : Sched M} (hs : Inv cfg mm env B Q io s) {h : Summary} (hh : s.halt = some h) :
    Q (obsOf h s.liveHeap) := by
  cases hs with
  | init => simp [Sched.init] at hh
  | run _ _ _ _ _ hh' => simp [hh'] at hh
  | ready _ _ _ _ hh' => simp [hh'] at hh
  | cready _ _ _ _ _ hh' => simp [hh'] at hh
  | term _ _ hh' => simp [hh'] at hh
  | halted _ _ hq => exact hq h hh

theorem obs_of_inv {s : Sched M} (hs : Inv cfg mm env B Q io s) {o : Obs} (ho : s.obs = some o) : Q o := by
  unfold Sched.obs at ho
  split at ho
  · rename_i h hh
    split at ho
    · cases ho; exact halt_of_inv hs hh
    · cases ho
  · cases ho

/-- Chains compose (track P3). -/
theorem RunF.trans {S T U : Fam M} (h1 : RunF cfg mm env S T) (h2 : RunF cfg mm env T U) :
    RunF cfg mm env S U := by
  induction h1 with
  | refl => exact h2
  | step S S' T hp hs _ ih => exact RunF.step S S' U hp hs (ih h2)
  | cede S S' T hp hs _ ih => exact RunF.cede S S' U hp hs (ih h2)

/-- A nonempty chain followed by a chain is a nonempty chain (track P3). -/
theorem RunF1.trans_runF {S T U : Fam M} (h1 : RunF1 cfg mm env S T) (h2 : RunF cfg mm env T U) :
    RunF1 cfg mm env S U := by
  obtain ⟨S', hp, hs, hr⟩ := h1
  exact ⟨S', hp, hs, RunF.trans hr h2⟩

/-- A nonempty chain is a chain (track P3). -/
theorem RunF1.runF {S T : Fam M} (h : RunF1 cfg mm env S T) : RunF cfg mm env S T := by
  obtain ⟨S', hp, hs, hr⟩ := h
  exact RunF.step S S' T hp hs hr

/-- **The single-fiber schedule lemma.** If the run from the initial family is good (every
boundary family has a nonempty chain to the next boundary or to an end family, and the end
families satisfy `Q`), then every observation of `io` over all preemptive schedules satisfies
`Q`. -/
theorem outcomes_of_good
    (hB : ∀ S, B S → Term Q S ∨ ∃ T, RunF1 cfg mm env S T ∧ (B T ∨ Term Q T))
    (hinit : Good cfg mm env B Q (initFam mm io)) :
    ∀ o, outcomesP cfg mm env io o → Q o := by
  rintro o ⟨fuel, cs, ho⟩
  exact obs_of_inv (inv_runP hB fuel cs _ (Inv.init hinit)) ho

/-- **The single-fiber schedule lemma, halt form** (track P3): every halt of a run of `io` (any
fuel, any `PChoice` list) satisfies `Q` with the live heap. -/
theorem halts_of_good
    (hB : ∀ S, B S → Term Q S ∨ ∃ T, RunF1 cfg mm env S T ∧ (B T ∨ Term Q T))
    (hinit : Good cfg mm env B Q (initFam mm io)) (fuel : Nat) (cs : List PChoice) {h : Summary}
    (hh : (runSchedStateP cfg mm env fuel cs (Sched.init mm io)).halt = some h) :
    Q (obsOf h (runSchedStateP cfg mm env fuel cs (Sched.init mm io)).liveHeap) :=
  halt_of_inv (inv_runP hB fuel cs _ (Inv.init hinit)) hh

end

end CatsEffectInLean.Proofs.Phase8.SingleFiber
