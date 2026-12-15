import CatsEffectInLean.Model.Timeout
import CatsEffectInLean.Model.Outcomes
import CatsEffectInLean.Model.WellFormed
import CatsEffectInLean.Model.IOInstance

/-!
# `timeoutTo` of an uncancelable source never evaluates the fallback (Phase 8, batch 8.7, track N2)

Source (c), Scaladoc sentences read in context (v3.7.1):

* `IO#timeoutTo` (`core/shared/src/main/scala/cats/effect/IO.scala:825-849`): "The resulting
  effect will always wait for the source effect to complete (and to complete its finalizers),
  and will return the source's outcome over sequencing the `fallback`. [...] If the source in
  uncancelable, `fallback` will never be evaluated." (`:843`)
* `IO#timeout` (`IO.scala:795-817`): "If the source effect is uncancelable, a
  `TimeoutException` will never be raised." (`:807`). `timeout` is `timeoutTo` with the fallback
  `IO.defer(IO.raiseError(new TimeoutException(...)))` (`IO.scala:818-823`), so the fallback of
  `timeout` is the raise of the `TimeoutException`.
* The kernel twins `GenTemporal#timeoutTo` and `GenTemporal#timeout`
  (`kernel/shared/src/main/scala/cats/effect/kernel/GenTemporal.scala:73-148`) have the same two
  sentences (`:85`, `:120`) and the same body shape (`:99-106`, `:135-148`); `IO` overrides
  `timeout` with `IO#timeout` (`IO.scala:2035-2043`).

## Statement

The source is `IO.uncancelable(_ => body)` (`IO.scala:1712-1713`): an `Uncancelable` whose body
function `k` is user code (even id) that ignores its `Poll` argument and returns the program
`body` (`IOI.Lam.constProg`). `body` is any user program (it may raise, cancel itself, start
fibers, sleep, never end).

The root program is a harness (namespace `hns`): it allocates `Ref` 0 with `0` (the token; the
first allocation of the run, so its id is `0`), then runs `src.timeoutTo(d, fallback)`, where the
fallback writes `1` into the token. Closure references are capabilities (decision 58): the
fallback code is the token handle `Val.ref 0`, so user code, which never holds `Ref` 0, can name
neither the fallback nor a timeout closure that captures it.

`timeoutToUncancelableNoFallback`: for every user environment that runs the harness and timeout
closures as mirrored (`HEnv`), every user body function `k`, body `body`, duration `d`, and every
run of the replay scheduler (`outcomes`: all fuel values and all `pick` lists), if the user code
is well formed (decision 27), the token is still `0` at the end: the fallback was never
evaluated.

`timeoutToUncancelableNoFallbackPos`: the same for `0 < d` (ordinary inputs; see below).

No other hypothesis. The model has only finite durations (`Nat`, the `Sleep` unit): `handleDuration`
(`GenTemporal.scala:316-323`) takes the finite branch. `IO.sleep(d)` with `d = 0` is `IO.cede`
(`IOFiber.scala:959`, `:979`); the zero duration is a legal `FiniteDuration`.

Observation limit: `outcomes` keeps only runs that stop with a Cats Effect result (`Obs`); the
fallback write is permanent, so a run that wrote the token and then stops shows it.

Model (all mirrored code): `Model/Timeout.lean` (`timeoutTo`), the `IOFiber` mirror with
`RacePair`, `Sleep`, `_cancel`, `_join`, `execR` (`Model/Step.lean`, `Model/Sched.lean`),
`counterMaskModel`, default `Config`.
-/

namespace CatsEffectInLean.Props.Phase8.TimeoutUncancelable

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Codec

/-- The namespace of the harness closures in `Codec.cloVal` (track N2 allocation 150–154). -/
def hns : Nat := 152

/-- The harness lambdas (library closures, odd ids). -/
inductive HLam where
  /-- The thunk of `IO.ref(0)` (`Ref.unsafe` in a `Delay`): allocate the token cell. -/
  | newCell
  /-- `token => src.timeoutTo(d, fallback)`, with `src = IO.uncancelable(k)`. -/
  | afterCell (k d : Nat)
  /-- The thunk of the fallback: `token.set(1)`. -/
  | write (r : Nat)
  deriving DecidableEq, Repr

/-- The closure value (`Codec.cloVal`, namespace `hns`). -/
def HLam.toVal : HLam → Val
  | .newCell => cloVal hns 0 []
  | .afterCell k d => cloVal hns 1 [.fn k, .nat d]
  | .write r => cloVal hns 2 [.ref r]

/-- The inverse of `HLam.toVal` on the tag and the fields (namespace already checked). -/
def HLam.ofFields : Nat → List Val → Option HLam
  | 0, [] => some .newCell
  | 1, [.fn k, .nat d] => some (.afterCell k d)
  | 2, [.ref r] => some (.write r)
  | _, _ => none

/-- The closure id (odd: a library closure). -/
def HLam.id (l : HLam) : Nat := 2 * valToNat l.toVal + 1

/-- The closure as a `Fn`. -/
def HLam.fn (l : HLam) : Fn := .user l.id

/-- Decode a harness closure id. -/
def HLam.ofId? (id : Nat) : Option HLam :=
  if isLibId id then
    match (cloOfId id).bind ofCloVal with
    | some (k, tag, fs) => if k == hns then HLam.ofFields tag fs else none
    | none => none
  else none

/-- The source and fallback codes of the timeout closures (`Model/Timeout.lean`, `srcIO`):
`Val.fn k` is `IO.uncancelable(k)`; `Val.ref r` is the fallback `r.set(1)`. -/
def srcIO : Val → IO
  | .fn k => .uncancelable (.user k)
  | .ref r => .delay (HLam.write r).fn
  | _ => .error { code := 999999, kind := .fatal }

/-- Run one harness closure. -/
def HLam.call (l : HLam) (arg : Val) (v : View) : UserResult :=
  match l, arg with
  | .newCell, _ => { effects := [.allocRef (.nat 0)], out := .ret (.ref v.refs.length) }
  | .afterCell k d, .ref r => { out := .prog (Timeout.timeoutToIO (.fn k) (.ref r) d) }
  | .write r, _ => { effects := [.writeRef r (.nat 1)], out := .ret .unit }
  | _, _ => { out := .throw { code := 999999, kind := .fatal } }

/-- The id of a timeout closure. -/
def tlamId (l : Timeout.TLam) : Nat := 2 * valToNat l.toVal + 1

/-- The environment runs the harness closures and the timeout closures as mirrored. User code
(even ids) is free. -/
def HEnv (env : UserEnv) : Prop :=
  (∀ (l : HLam) (arg : Val) (v : View), env.callV l.id arg v = HLam.call l arg v) ∧
  (∀ (l : Timeout.TLam) (arg : Val) (v : View), env.callV (tlamId l) arg v = Timeout.call srcIO l arg v)

/-- The library of the statement: the harness and the timeout closures. Each captured handle
must be held (`WF.capOK`), so user code names `afterCell` only with a closure it may name, and
`write r` or a timeout closure with the fallback `Val.ref r` only with a held `Ref` `r`. -/
def isLib (id : Nat) : Bool :=
  isLibId id &&
    match (cloOfId id).bind ofCloVal with
    | some (k, tag, fs) =>
      (k == hns && (HLam.ofFields tag fs).isSome) ||
        (k == Timeout.ns && (Timeout.TLam.ofFields tag fs).isSome)
    | none => false

/-- The `WellFormed` library. -/
@[reducible] def tlib : Lib := Lib.idFree isLib

/-- The root: `IO.ref(0).flatMap(token => IO.uncancelable(k).timeoutTo(d, token.set(1)))`. -/
def root (k d : Nat) : IO := .flatMap (.delay HLam.newCell.fn) (HLam.afterCell k d).fn

/-- `IO.scala:843` / `:807` (module doc): the fallback of `timeoutTo` on an uncancelable source
is never evaluated. -/
def timeoutToUncancelableNoFallback : Prop :=
  ∀ (env : UserEnv) (k : Nat) (body : IO) (d : Nat) (o : Obs),
    HEnv env →
    k % 2 = 0 →
    IOI.Lam.constProg env k body →
    WellFormed tlib [] env (root k d) →
    outcomes {} counterMaskModel env (root k d) o →
    o.refs[0]? = some (.nat 0)

/-- The same statement for positive durations (ordinary inputs). -/
def timeoutToUncancelableNoFallbackPos : Prop :=
  ∀ (env : UserEnv) (k : Nat) (body : IO) (d : Nat) (o : Obs),
    0 < d →
    HEnv env →
    k % 2 = 0 →
    IOI.Lam.constProg env k body →
    WellFormed tlib [] env (root k d) →
    outcomes {} counterMaskModel env (root k d) o →
    o.refs[0]? = some (.nat 0)

end CatsEffectInLean.Props.Phase8.TimeoutUncancelable
