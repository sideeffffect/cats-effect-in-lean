import CatsEffectInLean.Props.Phase7.Dispatcher

/-!
# `std.Dispatcher`: the result `Future` holds the effect's result (Phase 8 batch 8.13, track N8)

Success companion of `std.Dispatcher.canceledFutureFails` (CE-0147; review batch 32, N3).
Mirror: `Std/Dispatcher.lean` (track P7D). `DP` = `std/shared/src/main/scala/cats/effect/std/Dispatcher.scala`
at `v3.7.1`.

## Promise

`DP:62-66`: `unsafeToFutureCancelable` "Submits an effect to be executed, returning a `Future`
that holds the result of its evaluation, along with a cancelation token that can be used to cancel
the original effect." The twin `IO#unsafeToFutureCancelable` (`core/shared/src/main/scala/cats/effect/IO.scala:1092-1102`)
completes its `Future` with the value (`Succeeded`) or the error (`Errored`) of the fiber.

## Code (v3.7.1)

`promisory` (`DP:300-321`): `poll(fe.guarantee(completeState)).redeemWith(e =>
Sync[F].delay(result.failure(e)), a => Sync[F].delay(result.success(a))).void`. The worker runs
it through the executor (`DP:411-470`, `:615-621` for `parallel`, `:503` for `sequential`).

## Harness

The Phase 7 harness of `Props/Phase7/Dispatcher.lean` (cells, submissions, `use`), with another
task: the source `src j` is task `j` =
`enter(j) *> ws[j].attempt.flatMap(r => record(j, r) *> IO.fromEither(r))`. `record(j, r)` writes
`some r` to index `j` of harness cell 2 (unused in this harness: the task has no finalizer) and
sets the status of `j` to 2. So when the user program `ws[j]` ends with a value `x` or a non-fatal
error `e`, the task ends with the same value or error, and cell 2 holds `right x` or
`left (err e)`. The closures of the task are in namespace 163 (track N8); the user programs get no
handle (no dispatcher, no harness cell, no future).

Input `valInp ws`: every task is submitted by the `use` body with `unsafeToFutureCancelable`
(mode 0), no cancel, body and concurrent program `IO.pure(())`, `await = true`. Nothing in this
input cancels a task: no cancel action is called, `await = true` waits for the active effects
(`DP:130-133`), and the user programs hold no fiber. A user program can cancel itself
(`IO.canceled`); then it never records a result and the statement claims nothing for it.
`await = false` cancels running effects at the scope exit: that case is CE-0147
(`std.Dispatcher.canceledFutureFails`).

## Statement

`dispFutureValueV v`: for all user programs `ws`, both kinds (`par`), any worker count `n ≥ 1`,
any worker choices, any `Supervisor` map order, any fuel and any `PChoice` schedule: when the root
is done, every task `j` whose user program ended with `r` (cell 2 holds `some r`) has its result
promise completed with `r`. Variant `0` is Cats Effect v3.7.1. Wrong functions (`Std/Dispatcher.lean`):
`34` (the promise always fails) and `35` (the promise always holds `()`).
-/

namespace CatsEffectInLean.Props.Phase8.DispatcherValue

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Codec
open CatsEffectInLean.Props.Phase7.Dispatcher

/-- The namespace of the task closures (track N8: 163). -/
def vns : Nat := 163

/-- The closures of the value task. -/
inductive VLam where
  /-- `_ => ws[j].attempt.flatMap(vRec j)`, after `enter(j)`. -/
  | vRun (j : Nat)
  /-- `r => record(j, r) *> IO.fromEither(r)`. -/
  | vRec (j : Nat)
  /-- Thunk: cell 2 at `j` := `some r`, status of `j` := 2. -/
  | vSave (j : Nat) (r : Val)
  /-- `_ => IO.fromEither(r)`. -/
  | vRet (r : Val)
  deriving DecidableEq, Repr

def VLam.toVal : VLam → Val
  | .vRun j => cloVal vns 0 [.nat j]
  | .vRec j => cloVal vns 1 [.nat j]
  | .vSave j r => cloVal vns 2 [.nat j, r]
  | .vRet r => cloVal vns 3 [r]

def VLam.ofFields : Nat → List Val → Option VLam
  | 0, [.nat j] => some (.vRun j)
  | 1, [.nat j] => some (.vRec j)
  | 2, [.nat j, r] => some (.vSave j r)
  | 3, [r] => some (.vRet r)
  | _, _ => none

/-- The closure id (odd: library side, not public). -/
def VLam.id (l : VLam) : Nat := 2 * valToNat l.toVal + 1

def VLam.fn (l : VLam) : Fn := .user l.id

def VLam.ofId? (id : Nat) : Option VLam :=
  if isLibId id then
    match (cloOfId id).bind ofCloVal with
    | some (k, tag, fs) => if k == vns then VLam.ofFields tag fs else none
    | none => none
  else none

/-- Task `j`: `enter(j) *> ws[j].attempt.flatMap(vRec j)`. -/
def taskV (j : Nat) : IO := .flatMap (.delay (HLam.enter j).fn) (VLam.vRun j).fn

/-- Run a task closure. -/
def VLam.call (x : Inp) (h : VLam) (arg : Val) (w : View) : UserResult :=
  let bad : UserResult := { out := .throw CatsEffectInLean.Std.Dispatcher.illErr }
  match h with
  | .vRun j => { out := .prog (.flatMap (.attempt (x.ws.getD j (.pure .unit))) (VLam.vRec j).fn) }
  | .vRec j => { out := .prog (.flatMap (.delay (VLam.vSave j arg).fn) (VLam.vRet arg).fn) }
  | .vSave j r => { effects := [setIn w.refs 2 j (.some r), setIn w.refs 0 j (.nat 2)], out := .ret .unit }
  | .vRet r =>
    match r with
    | .right v => { out := .prog (.pure v) }
    | .left (.err e) => { out := .prog (.error e) }
    | _ => bad

/-- The external sources: a harness source `src j` is the value task `j`. -/
def ioOfV : Val → IO
  | .fn id =>
    match HLam.ofId? id with
    | some (.src j) => taskV j
    | _ => .error CatsEffectInLean.Std.Dispatcher.illErr
  | _ => .error CatsEffectInLean.Std.Dispatcher.illErr

/-- Task closures, then the Phase 7 harness, then user code `u`. -/
def harnessedV (x : Inp) (u : UserEnv) : UserEnv where
  call id arg refs := match VLam.ofId? id with
    | some h => h.call x arg { refs }
    | none => (harnessed x u).call id arg refs
  callV id arg w := match VLam.ofId? id with
    | some h => h.call x arg w
    | none => (harnessed x u).callV id arg w

/-- The user environment: the mirror, the harness with the value task, user code `u`. -/
def envV (ho : List Val → List Val) (x : Inp) (u : UserEnv) : UserEnv :=
  CatsEffectInLean.Std.Dispatcher.env ho ioOfV (harnessedV x u)

/-- The final state: `fuel` micro-steps of the preemptive scheduler with choices `cs`. -/
def runV (ho : List Val → List Val) (par aw : Bool) (n : Nat) (wc : Val) (x : Inp) (u : UserEnv)
    (fuel : Nat) (cs : List PChoice) (v : Nat := 0) : Sched CounterMask :=
  runSchedStateP {} counterMaskModel (envV ho x u) fuel cs
    (Sched.init counterMaskModel (prog par aw n wc x.ws.length v))

/-- The tasks `ws`, all submitted by the `use` body with `unsafeToFutureCancelable`, no cancel. -/
def valInp (ws : List IO) : Inp :=
  { ws, ps := List.replicate ws.length 0, ms := List.replicate ws.length 0, cn := [],
    c := .pure .unit, b := .pure .unit, sw := false }

/-! ## Observations -/

/-- The result that the user program of task `j` ended with (cell 2 holds `some r`). -/
def resV {M : Type} (s : Sched M) (j : Nat) : Option Val :=
  match (lst (s.liveHeap.refs.getD 2 .unit))[j]? with
  | some (.some r) => some r
  | _ => none

/-- The value of the result promise of task `j`: cell 6 holds the submission result
`pair (ref result) cancel`; a promise cell is `pair forget r`, `r = some x` when completed. -/
def promOf {M : Type} (s : Sched M) (j : Nat) : Option Val :=
  match (lst (s.liveHeap.refs.getD 6 .unit))[j]? with
  | some (.pair (.ref p) _) =>
    match s.liveHeap.refs.getD p .unit with
    | .pair _ (.some r) => some r
    | _ => none
  | _ => none

/-! ## Hypotheses and statement -/

/-- The user programs are well-formed (decision 27) in the value environment, for every map order. -/
def AllWFV (ho : List Val → List Val) (x : Inp) (u : UserEnv) : Prop :=
  ∀ p ∈ x.b :: x.c :: x.ws, WellFormed dispLib [] (envV ho x u) p

/-- A map order, at least one worker, well-formed user programs. -/
def HypV (ho : List Val → List Val) (n : Nat) (x : Inp) (u : UserEnv) : Prop :=
  IsOrder ho ∧ 1 ≤ n ∧ AllWFV ho x u

/-- The statement with mirror variant `v` (`v = 0`: Cats Effect v3.7.1). -/
def dispFutureValueV (v : Nat) : Prop :=
  ∀ (u : UserEnv) (ho : List Val → List Val) (par : Bool) (n : Nat) (wc : Val) (ws : List IO),
    HypV ho n (valInp ws) u →
    ∀ (fuel : Nat) (cs : List PChoice) (oc : Outcome),
      (runV ho par true n wc (valInp ws) u fuel cs v).halt = some (.done oc) →
      ∀ j < ws.length, ∀ r : Val,
        resV (runV ho par true n wc (valInp ws) u fuel cs v) j = some r →
        promOf (runV ho par true n wc (valInp ws) u fuel cs v) j = some r

/-- The registered statement (Cats Effect v3.7.1). -/
def dispFutureValue : Prop := dispFutureValueV 0

end CatsEffectInLean.Props.Phase8.DispatcherValue
