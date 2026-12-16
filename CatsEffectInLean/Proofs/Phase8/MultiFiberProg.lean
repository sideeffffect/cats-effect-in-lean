import CatsEffectInLean.Proofs.Phase8.MultiFiber

/-!
# A progress lemma for the multi-fiber schedule lemma (Phase 8 batch 8.13, track Q8)

`MultiFiber.outcomes_of_spec` says: every observation in `outcomesP` satisfies `Q`. It says
nothing about the existence of an observation. A statement of the form "for every run of A
there is a run of B" (`std.Queue.twinSeq`) also needs a run of B that halts (review batch 24
N3, review batch 23 N1).

`exists_obs_of_prog`: if a `Spec` `S` has *ranked* good states (`Prog`), then some fuel and
some `PChoice` list give an observation, and it satisfies `Q`. The obligations:

* `runR r x t` and `idleR r fs h` refine `S.run` and `S.idle` with a rank `r : Rk`
  (`Nat × Nat × Nat`, lexicographic, well-founded);
* one run-loop iteration of a ranked running state gives a state of smaller rank. One exception:
  the auto-yield (`IOFiber.scala:226-240`) gives a world of the same rank, and only when the
  auto-cede counter has reached the threshold (`a ≤ cancelationCheckThreshold`);
* in a ranked world where the root has no outcome and the ready list is not empty, there is one
  ready task (the schedule chooses it) whose `run()` gives a state of rank at most the world's
  rank, with full counters (`cancelationCheckThreshold < autoCedeIters`), or a world of smaller
  rank.

The potential of a scheduler state is the rank and a bit: a running state with a low auto-cede
counter is above the world after its auto-yield, which is above the running state after the
next `run()`. Each chosen tick lowers the potential, so a halt is reachable. The schedule uses
only `pick` choices (no `preempt`).
-/

namespace CatsEffectInLean.Proofs.Phase8.MultiFiberProg

open CatsEffectInLean.Model
open CatsEffectInLean.Proofs.Phase8.SingleFiber (obsOf)
open CatsEffectInLean.Proofs.Phase8.MultiFiber

set_option autoImplicit false
set_option warn.classDefReducibility false

/-- Ranks: lexicographic triples of naturals. -/
abbrev Rk := Nat × Nat × Nat

/-- The order of ranks (lexicographic). -/
def RkLt (a b : Rk) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 < b.2.2)))

/-- The lexicographic order of the core library on triples. -/
def lexWf : WellFoundedRelation Rk := Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)

theorem rkLt_sub {a b : Rk} (h : RkLt a b) : lexWf.rel a b := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  rcases h with h | ⟨e1, h | ⟨e2, h⟩⟩
  · exact Prod.Lex.left _ _ h
  · simp only at e1; subst e1; exact Prod.Lex.right _ (Prod.Lex.left _ _ h)
  · simp only at e1 e2; subst e1 e2; exact Prod.Lex.right _ (Prod.Lex.right _ h)

/-- The well-founded order of ranks. -/
def rkWf : WellFoundedRelation Rk := ⟨RkLt, Subrelation.wf rkLt_sub lexWf.wf⟩

/-- The well-founded order of potentials (rank, bit). -/
def potWf : WellFoundedRelation (Rk × Nat) := Prod.lex rkWf Nat.lt_wfRel

theorem rkLt_left {a b : Nat} (x y : Nat × Nat) (h : a < b) : RkLt (a, x) (b, y) := .inl h

theorem rkLt_mid (a : Nat) {b c : Nat} (x y : Nat) (h : b < c) : RkLt (a, b, x) (a, c, y) := .inr ⟨rfl, .inl h⟩

theorem rkLt_right (a b : Nat) {x y : Nat} (h : x < y) : RkLt (a, b, x) (a, b, y) := .inr ⟨rfl, .inr ⟨rfl, h⟩⟩

theorem rkLt_trans {a b c : Rk} (h1 : RkLt a b) (h2 : RkLt b c) : RkLt a c := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  obtain ⟨c1, c2, c3⟩ := c
  unfold RkLt at *
  simp only at *
  omega

section
variable {M : Type} (cfg : Config) (mm : MaskModel M) (env : UserEnv)

/-- A step result of a ranked running state with auto-cede counter `a` is good and of smaller
rank (the auto-yield: the same rank, only at a low counter). -/
def GoodResR (runR : Rk → Exec M → IO → Prop) (idleR : Rk → List (Fiber M) → Heap → Prop) (r : Rk) (a : Nat) :
    StepResult M → Prop
  | .continue l => l.pendingCancel = false ∧ l.exec.heap.broken = none ∧ ∃ r', RkLt r' r ∧ runR r' l.exec l.cur
  | .yielded x => x.heap.broken = none ∧ ∃ r', idleR r' (finFibers x) x.heap ∧
      (RkLt r' r ∨ (r' = r ∧ a ≤ cfg.cancelationCheckThreshold))
  | .suspended x | .done _ x => x.heap.broken = none ∧ ∃ r', idleR r' (finFibers x) x.heap ∧ RkLt r' r
  | .fatal _ _ | .uncaught _ _ | .aborted _ _ => False

/-- A `run()` result from a ranked world: a running state with full counters and rank at most
`r`, or a world of smaller rank. -/
def ResR (runR : Rk → Exec M → IO → Prop) (idleR : Rk → List (Fiber M) → Heap → Prop) (r : Rk) :
    StepResult M → Prop
  | .continue l => l.pendingCancel = false ∧ l.exec.heap.broken = none ∧
      cfg.cancelationCheckThreshold < l.autoCedeIters ∧ ∃ r', (r' = r ∨ RkLt r' r) ∧ runR r' l.exec l.cur
  | .yielded x | .suspended x | .done _ x => x.heap.broken = none ∧ ∃ r', idleR r' (finFibers x) x.heap ∧ RkLt r' r
  | .fatal _ _ | .uncaught _ _ | .aborted _ _ => False

variable {cfg mm env} {Q : Obs → Prop} {io : IO}

/-- The ranked obligations over a `Spec`. -/
structure Prog (S : Spec cfg mm env Q io) where
  runR : Rk → Exec M → IO → Prop
  idleR : Rk → List (Fiber M) → Heap → Prop
  run_of : ∀ r x t, runR r x t → S.run x t
  idle_of : ∀ r fs h, idleR r fs h → S.idle fs h
  init : ∃ r, idleR r [Fiber.new mm 0 .unit 0 io (some .root)] { refs := [], ready := [.fiber 0] }
  step : ∀ r x t, runR r x t → ∀ c a, GoodResR cfg runR idleR r a (step cfg mm env true ⟨x, t, c, a, false⟩)
  resume : ∀ r fs h, idleR r fs h → (fs[0]?).bind (·.outcome) = none → h.ready ≠ [] →
    ∃ i, ∃ (hi : i < h.ready.length), ∃ j f, h.ready[i] = .fiber j ∧ fs[j]? = some f ∧
      ResR cfg runR idleR r (resume cfg mm env { fib := f, heap := { h with ready := h.ready.eraseIdx i }, fibers := fs })

/-- The bit of a running state: high when the next counter check can auto-yield. -/
def bit (cfg : Config) (a : Nat) : Nat := if a ≤ cfg.cancelationCheckThreshold then 2 else 0

theorem bit_le (cfg : Config) (a : Nat) : bit cfg a ≤ 2 := by
  unfold bit; split <;> omega

/-- The ranked invariant of the scheduler states, with the potential `p`. -/
inductive InvR {S : Spec cfg mm env Q io} (P : Prog S) : Rk × Nat → Sched M → Prop
  | run (s : Sched M) (l : Loop M) (r : Rk) : s.halt = none → s.cur = some l → l.pendingCancel = false →
      l.exec.heap.broken = none → P.runR r l.exec l.cur → InvR P (r, bit cfg l.autoCedeIters) s
  | idle (s : Sched M) (r : Rk) : s.halt = none → s.cur = none → P.idleR r s.fibers s.heap → InvR P (r, 1) s

theorem inv_of_invR {S : Spec cfg mm env Q io} {P : Prog S} {p : Rk × Nat} {s : Sched M} (h : InvR P p s) :
    Inv S s := by
  cases h with
  | run s l r hh hc hpc hb hr => exact Inv.run s l hh hc hpc hb (P.run_of _ _ _ hr)
  | idle s r hh hc hi => exact Inv.idle s hh hc (P.idle_of _ _ _ hi)

theorem pot_lt_left {r r' : Rk} (b b' : Nat) (h : RkLt r' r) : potWf.rel (r', b') (r, b) := Prod.Lex.left _ _ h

theorem pot_lt_right (r : Rk) {b b' : Nat} (h : b' < b) : potWf.rel (r, b') (r, b) := Prod.Lex.right _ h

/-- The state after a good ranked step result. -/
theorem invR_after_step {S : Spec cfg mm env Q io} (P : Prog S) {s : Sched M} (hh : s.halt = none) {r : Rk} {a : Nat}
    {res : StepResult M} (hr : GoodResR cfg P.runR P.idleR r a res) :
    ∃ p', InvR P p' (s.after res).checkBroken.norm ∧ potWf.rel p' (r, bit cfg a) := by
  cases res with
  | «continue» l =>
    obtain ⟨hpc, hbr, r', hlt, hrun⟩ := hr
    refine ⟨_, InvR.run _ l r' ?_ ?_ hpc hbr hrun, pot_lt_left _ _ hlt⟩ <;>
      simp [Sched.after, Sched.checkBroken, Sched.liveHeap, hbr, Sched.norm, hh]
  | yielded x =>
    obtain ⟨hbr, r', hidle, hlt⟩ := hr
    refine ⟨(r', 1), InvR.idle _ r' ?_ ?_ ?_, ?_⟩
    · simp [Sched.after, Sched.checkBroken, Sched.liveHeap, Sched.finish, hbr, Sched.norm, hh]
    · simp [Sched.after, Sched.checkBroken, Sched.liveHeap, Sched.finish, hbr, Sched.norm]
    · simpa [Sched.after, Sched.checkBroken, Sched.liveHeap, Sched.finish, hbr, Sched.norm, finFibers] using hidle
    · rcases hlt with hlt | ⟨rfl, ha⟩
      · exact pot_lt_left _ _ hlt
      · exact pot_lt_right _ (by simp [bit, ha])
  | suspended x | done _ x =>
    obtain ⟨hbr, r', hidle, hlt⟩ := hr
    refine ⟨(r', 1), InvR.idle _ r' ?_ ?_ ?_, pot_lt_left _ _ hlt⟩
    · simp [Sched.after, Sched.checkBroken, Sched.liveHeap, Sched.finish, hbr, Sched.norm, hh]
    · simp [Sched.after, Sched.checkBroken, Sched.liveHeap, Sched.finish, hbr, Sched.norm]
    · simpa [Sched.after, Sched.checkBroken, Sched.liveHeap, Sched.finish, hbr, Sched.norm, finFibers] using hidle
  | fatal _ _ | uncaught _ _ | aborted _ _ => exact hr.elim

/-- The state after a good ranked `run()` result. -/
theorem invR_after_resume {S : Spec cfg mm env Q io} (P : Prog S) {s : Sched M} (hh : s.halt = none) {r : Rk}
    {res : StepResult M} (hr : ResR cfg P.runR P.idleR r res) :
    ∃ p', InvR P p' (s.after res).checkBroken.norm ∧ potWf.rel p' (r, 1) := by
  cases res with
  | «continue» l =>
    obtain ⟨hpc, hbr, hcnt, r', hle, hrun⟩ := hr
    have hb : bit cfg l.autoCedeIters = 0 := by simp [bit]; omega
    refine ⟨_, InvR.run _ l r' ?_ ?_ hpc hbr hrun, ?_⟩
    · simp [Sched.after, Sched.checkBroken, Sched.liveHeap, hbr, Sched.norm, hh]
    · simp [Sched.after, Sched.checkBroken, Sched.liveHeap, hbr, Sched.norm, hh]
    · rw [hb]
      rcases hle with rfl | hlt
      · exact pot_lt_right _ (by omega)
      · exact pot_lt_left _ _ hlt
  | yielded x | suspended x | done _ x =>
    obtain ⟨hbr, r', hidle, hlt⟩ := hr
    refine ⟨(r', 1), InvR.idle _ r' ?_ ?_ ?_, pot_lt_left _ _ hlt⟩
    · simp [Sched.after, Sched.checkBroken, Sched.liveHeap, Sched.finish, hbr, Sched.norm, hh]
    · simp [Sched.after, Sched.checkBroken, Sched.liveHeap, Sched.finish, hbr, Sched.norm]
    · simpa [Sched.after, Sched.checkBroken, Sched.liveHeap, Sched.finish, hbr, Sched.norm, finFibers] using hidle
  | fatal _ _ | uncaught _ _ | aborted _ _ => exact hr.elim

/-- One chosen tick: the run halts, or the potential goes down. -/
theorem tick_progress {S : Spec cfg mm env Q io} (P : Prog S) {p : Rk × Nat} {s : Sched M} (hs : InvR P p s) :
    ∃ c, (s.tickP cfg mm env c).halt.isSome ∨ ∃ p', InvR P p' (s.tickP cfg mm env c) ∧ potWf.rel p' p := by
  cases hs with
  | run s l r hh hcur hpc hbr hrun =>
    obtain ⟨x, t, ci, ai, pc⟩ := l
    simp only at hpc hbr hrun ⊢
    subst hpc
    refine ⟨.pick 0, .inr ?_⟩
    have e : s.tickP cfg mm env (.pick 0) =
        (s.after (step cfg mm env true ⟨x, t, ci, ai, false⟩)).checkBroken.norm := by
      simp [Sched.tickP, Sched.tick, hcur]
    rw [e]
    exact invR_after_step P hh (P.step r x t hrun ci ai)
  | idle s r hh hcur hidle =>
    cases hoc : (s.fibers[0]?).bind (·.outcome) with
    | some oc =>
      refine ⟨.pick 0, .inl ?_⟩
      simp [Sched.tickP, Sched.tick, hcur, hoc, Sched.stop, hh, Sched.norm]
    | none =>
      cases hrd : s.heap.ready with
      | nil =>
        obtain ⟨htm, -⟩ := S.blocked _ _ (P.idle_of _ _ _ hidle) hoc hrd
        refine ⟨.pick 0, .inl ?_⟩
        simp [Sched.tickP, Sched.tick, hcur, hoc, hrd, htm, Sched.stop, hh, Sched.norm, Nat.not_succ_le_self]
      | cons t rest =>
        obtain ⟨i, hi, j, f, htj, hfj, hres⟩ := P.resume _ _ _ hidle hoc (by rw [hrd]; simp)
        refine ⟨.pick i, .inr ?_⟩
        have hi' : i < rest.length + 1 := by have := hi; rw [hrd] at this; simpa using this
        have hmod : i % (rest.length + 1) = i := Nat.mod_eq_of_lt hi'
        have hget : (t :: rest)[i]? = some (.fiber j) := by
          rw [← hrd, List.getElem?_eq_getElem hi, htj]
        simp only [Sched.tickP, Sched.tick, hcur, hoc, Nat.not_succ_le_self, ite_false, hrd, List.length_cons]
        rw [show max 1 (rest.length + 1) = rest.length + 1 from by omega]
        simp only [hmod, hget]
        simp only [Sched.runTask, hfj]
        refine invR_after_resume P (by exact hh) ?_
        rw [hrd] at hres
        exact hres

/-- From a ranked state, some fuel and some `PChoice` list reach a halt (with the invariant). -/
theorem reach_halt {S : Spec cfg mm env Q io} (P : Prog S) :
    ∀ (p : Rk × Nat) (s : Sched M), InvR P p s →
      ∃ fuel cs, Inv S (runSchedStateP cfg mm env fuel cs s) ∧ (runSchedStateP cfg mm env fuel cs s).halt.isSome := by
  intro p
  induction p using (potWf).wf.induction with
  | _ p ih =>
    intro s hs
    have hinv := inv_of_invR hs
    have hh : s.halt = none := by cases hs <;> assumption
    obtain ⟨c, hc⟩ := tick_progress P hs
    have hinv' := inv_tick S hinv hh c
    rcases hc with hhalt | ⟨p', hs', hlt⟩
    · refine ⟨1, [c], ?_, ?_⟩
      · rw [runSchedStateP_succ cfg mm env 0 c [] s hh]; exact hinv'
      · rw [runSchedStateP_succ cfg mm env 0 c [] s hh]; exact hhalt
    · obtain ⟨fuel, cs, h1, h2⟩ := ih p' hlt _ hs'
      refine ⟨fuel + 1, c :: cs, ?_, ?_⟩
      · rw [runSchedStateP_succ cfg mm env fuel c cs s hh]; exact h1
      · rw [runSchedStateP_succ cfg mm env fuel c cs s hh]; exact h2

/-- **The progress lemma.** With ranked obligations, some run of `io` halts with an observation,
and the observation satisfies `Q`. `hQ`: an observation that satisfies `Q` is a Cats Effect
result (not out of fuel). -/
theorem exists_obs_of_prog {S : Spec cfg mm env Q io} (P : Prog S)
    (hQ : ∀ o, Q o → o.summary.isResult = true) : ∃ o, outcomesP cfg mm env io o ∧ Q o := by
  obtain ⟨r0, h0⟩ := P.init
  have hs : InvR P (r0, 1) (Sched.init mm io : Sched M) := InvR.idle _ r0 rfl rfl h0
  obtain ⟨fuel, cs, hinv, hhalt⟩ := reach_halt P _ _ hs
  obtain ⟨h, hh⟩ := Option.isSome_iff_exists.mp hhalt
  cases hinv with
  | run _ hh' => simp [hh'] at hh
  | idle hh' => simp [hh'] at hh
  | halted _ hq =>
    have hqo := hq h hh
    have hres : h.isResult = true := hQ _ hqo
    refine ⟨obsOf h (runSchedStateP cfg mm env fuel cs (Sched.init mm io)).liveHeap, ⟨fuel, cs, ?_⟩, hqo⟩
    simp only [runObsP, Sched.obs, hh, hres, ite_true, obsOf]

end

end CatsEffectInLean.Proofs.Phase8.MultiFiberProg
