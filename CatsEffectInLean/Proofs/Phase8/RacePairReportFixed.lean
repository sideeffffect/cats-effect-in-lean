import CatsEffectInLean.Props.Phase8.RacePairReport

/-!
# CE-0141 fixed twin (decision 39; review batch 21, C3)

The fix (`bugs/CE-0141.yaml`, `possible_fix`, second form): when the race is decided, the
loser's race callback is cleared, so the loser has no receiver left (as a `start` fiber) and
`done` takes the report branch (`IOFiber.scala:1099-1103`) for an `Errored` outcome. A later
`join` pushes its own callback, as for `start`.

The mirrored model (`Model/Step.lean`) is not changed. The twin is a fixed scheduler step
`tickPFixed = clearDecided ∘ tickP`: after every micro-step of the preemptive scheduler,
`clearDecided` removes from every fiber that has no outcome yet each race callback (`raceLeft`,
`raceRight`, constructor slot `0`) whose `ContState` already holds a result (the race is
decided). This is the fix at the point where the winner's callback stores the result: the
winner's `done` runs in its own micro-step, so the loser cannot run between that store and the
clearing.

What the clearing removes: in v3.7.1 the loser's race callback, called after the race is
decided, is a no-op (`contCallback`, `.result _ => x`, `IOFiber.scala:739`), apart from the
internal trace event `outcomeCb`, which `Obs` does not contain. So the clearing changes only
the report branch of `done`.

Kernel-checked on the refuting input of `Proofs/Phase8/RacePairReport.lean` (`fb =
raiseError(E7)`, `w = IO.unit`):

* `fixed_race`: one run of `racePair(IO.unit, fb) >> w` with the fixed step reports `E7`, so the
  fixed twin meets `racePairLoserReported` on this input (the start side can report only `E7`,
  the only error of the program);
* `fixed_start`: the fixed step does not change the `start` side (`startCs` reports `E7`, the
  run of `RacePairReport.startRun`);
* `v371_race`: the v3.7.1 step gives no report on the same schedule as `fixed_race` (all
  schedules: `RacePairReport.raceSet`, exact set, heavy module);
* `fixed_noFalseReport` (wrong-function guard, "always report"): a loser that succeeds is
  never reported (93 schedules);
* `fixed_joined`: a joined failed loser can end with no report, as a joined `start` fiber
  (the `join` callback still counts as a receiver).
-/

namespace CatsEffectInLean.Proofs.Phase8.RacePairReportFixed

open CatsEffectInLean.Model
open CatsEffectInLean.Props.Phase8.RacePairReport

/-! The user code and programs of `Proofs/Phase8/RacePairReport.lean` (copied: that module is
heavy, decision 69, and this module must not import it). -/

def cR : Nat → UserResult
  | 5 => { out := .prog (.pure .unit) }
  | _ => { out := .throw { code := 0 } }

def cu : UserEnv where
  call id _ _ := cR (id / 2)

def fb : IO := .error { code := 7 }
def w : IO := .pure .unit

/-- The `ContState` of a race callback, or `none` for another callback. -/
def raceState : OutcomeCb → Option Nat
  | .raceLeft s _ | .raceRight s _ => some s
  | _ => none

/-- `true` if `ContState` `s` holds a result (the race is decided). -/
def decided (h : Heap) (s : Nat) : Bool :=
  match h.conts[s]? with
  | some { value := .result _, .. } => true
  | _ => false

/-- Clear the decided race callbacks of a fiber that has no outcome yet. -/
def clearFib {M : Type} (h : Heap) (f : Fiber M) : Fiber M :=
  if f.outcome.isNone then
    { f with callbacks := f.callbacks.filter fun p =>
        !(p.1 == 0 && match raceState p.2 with | some s => decided h s | none => false) }
  else f

/-- Apply `clearFib` to every fiber (the live table while a task runs). -/
def clearDecided {M : Type} (s : Sched M) : Sched M :=
  match s.cur with
  | some l =>
    let h := l.exec.heap
    { s with cur := some { l with exec := { l.exec with
        fib := clearFib h l.exec.fib, fibers := l.exec.fibers.map (clearFib h) } } }
  | none => { s with fibers := s.fibers.map (clearFib s.heap) }

section
variable {M : Type} (cfg : Config) (mm : MaskModel M) (env : UserEnv)

/-- The fixed micro-step. -/
def tickPFixed (s : Sched M) (c : PChoice) : Sched M := clearDecided (s.tickP cfg mm env c)

/-- `runSchedStateP` with the fixed micro-step. A fold, not a recursive `def`: a `TwinChecks`
module must not contain one (Lean adds a `partial` `_unsafe_rec`; `tools/ModuleAxioms.lean`). -/
def runSchedStatePFixed (fuel : Nat) (cs : List PChoice) (s : Sched M) : Sched M :=
  ((List.range fuel).foldl (fun (st : List PChoice × Sched M) _ =>
    match st.2.halt with
    | some _ => st
    | none => (st.1.tail, tickPFixed cfg mm env st.2 (st.1.headD (.pick 0)))) (cs, s)).2

/-- `runObsP` with the fixed micro-step. -/
def runObsPFixed (fuel : Nat) (cs : List PChoice) (io : IO) : Option Obs :=
  (runSchedStatePFixed cfg mm env fuel cs (Sched.init mm io)).obs

end

/-! ## Checks -/

/-- All picks of task 0: `IO.unit` (fiber A) wins, `fb` (fiber B) loses. -/
def raceCs : List PChoice := List.replicate 300 (.pick 0)

/-- Copy of `RacePairReport.startCs`. -/
def startCs : List PChoice := [.pick 0, .pick 0, .pick 0, .preempt] ++ List.replicate 50 (.pick 0)

def reportsE7 (r : Option Obs) : Bool := (r.map fun o => o.reports.contains { code := 7 }).getD false
def noReport (r : Option Obs) : Bool := (r.map fun o => o.reports.isEmpty).getD false

theorem fixed_race : reportsE7 (runObsPFixed {} counterMaskModel cu 400 raceCs (raceP fb 10)) = true := by
  decide +kernel

theorem v371_race : noReport (runObsP {} counterMaskModel cu 400 raceCs (raceP fb 10)) = true := by
  decide +kernel

theorem fixed_start : reportsE7 (runObsPFixed {} counterMaskModel cu 400 startCs (startP fb 10)) = true := by
  decide +kernel

/-- A schedule family: all picks of task 0, 1 or 2, and `k` picks of task `i`, one preemption,
then picks of task 0 (`k < 30`, `i < 3`): 93 schedules. -/
def fam : List (List PChoice) :=
  [0, 1, 2].map (fun i => List.replicate 300 (.pick i)) ++
  (List.range 30).flatMap fun k =>
    [0, 1, 2].map fun i => List.replicate k (.pick i) ++ [.preempt] ++ List.replicate 300 (.pick 0)

/-- Wrong-function guard ("always report"): with a loser that succeeds, the fixed twin reports
nothing on the family. -/
theorem fixed_noFalseReport :
    fam.all (fun cs => noReport (runObsPFixed {} counterMaskModel cu 400 cs (raceP (.pure .unit) 10))) = true := by
  decide +kernel

/-- A continuation (user function 12) that joins the fiber: `fib.join` for `start`, the loser's
`join` for `racePair`, `IO.unit` when the race gives no loser handle to the left side. -/
def joinRes (arg : Val) (v : View) : UserResult :=
  match arg with
  | .fiber b | .left (.pair _ (.fiber b)) => { out := .prog (IO.joinOf b (v.outcomes[b]?.join)) }
  | _ => { out := .prog (.pure .unit) }

def cj : UserEnv where
  call id _ _ := cR (id / 2)
  callV id arg v := if id = 12 then joinRes arg v else cR (id / 2)

def joinedNoReport (r : Option Obs) : Bool :=
  (r.map fun o => o.reports.isEmpty &&
    o.summary == .done (.succeeded (.ocErrored { code := 7 }))).getD false

/-- The join callback still counts as a receiver in the fixed twin: in some run the caller
joins the failed loser and nothing is reported (as for a joined `start` fiber). -/
theorem fixed_joined :
    fam.any (fun cs => joinedNoReport (runObsPFixed {} counterMaskModel cj 400 cs (raceP fb 12))) = true ∧
    fam.any (fun cs => joinedNoReport (runObsPFixed {} counterMaskModel cj 400 cs (startP fb 12))) = true := by
  decide +kernel

/-- All checks (the list of `scripts/check_twin_checks.sh`). -/
theorem all_checks :
    reportsE7 (runObsPFixed {} counterMaskModel cu 400 raceCs (raceP fb 10)) = true ∧
    noReport (runObsP {} counterMaskModel cu 400 raceCs (raceP fb 10)) = true ∧
    reportsE7 (runObsPFixed {} counterMaskModel cu 400 startCs (startP fb 10)) = true ∧
    fam.all (fun cs => noReport (runObsPFixed {} counterMaskModel cu 400 cs (raceP (.pure .unit) 10))) = true ∧
    (fam.any (fun cs => joinedNoReport (runObsPFixed {} counterMaskModel cj 400 cs (raceP fb 12))) = true ∧
     fam.any (fun cs => joinedNoReport (runObsPFixed {} counterMaskModel cj 400 cs (startP fb 12))) = true) :=
  ⟨fixed_race, v371_race, fixed_start, fixed_noFalseReport, fixed_joined⟩

end CatsEffectInLean.Proofs.Phase8.RacePairReportFixed
