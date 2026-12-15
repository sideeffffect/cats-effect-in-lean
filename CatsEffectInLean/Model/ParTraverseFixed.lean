import CatsEffectInLean.Model.ParTraverse

/-!
# `parTraverseN` fixed twin for CE-0142 (Phase 8, batch 8.6, track N)

Not Cats Effect v3.7.1. A fixed variant of the mirror in `Model/ParTraverse.lean`, after the open
upstream pull request typelevel/cats-effect#4736 ("Fix parTraverseN race", 2026-12-05, not merged
on 2026-12-15). It changes two closures of the v3.7.1 mirror with an environment wrapper
(`fixedEnv`), so the rest of the mirror is shared:

1. `k3` (`K/GC:245`): `results.flatMap(_.sequence).onCancel(cancelAllAndJoin)` becomes
   `results.flatMap(_.sequence).handleErrorWith(e => joinAll *> raiseError(e)).onCancel(cancelAllAndJoin)`,
   with `joinAll = supervision.get.flatMap(_.toList.traverse_(_._1.join.void))` (the second half of
   `cancelAllAndJoin`, `PT.thenJoinAll`). The pull request uses
   `guaranteeCase { case Errored(_) => joinAll; case Canceled() => cancelAllAndJoin; ... }`; the
   difference is the mask of the `joinAll` step, which matters only for an outside cancel during
   it (the statements here have no outside cancel). So this is a fix in the style of #4736, not
   an exact mirror of it.
2. `ifCan` (`K/GC:205-213`): `result.complete(oc) <* cancelAll(None).start` becomes
   `result.complete(oc) <* cancelAll(None)` (#4736 drops the `.start`).

Closures of namespace 151 (track N: 150..154): `errJoin s` (`e => joinAll *> raiseError(e)`) and
`reraise e` (`_ => raiseError(e)`).
-/

namespace CatsEffectInLean.Model.ParTraverse

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Codec

/-- The closures of the fixed twin (namespace 151). -/
inductive FX where
  | errJoin (s : Nat)
  | reraise (e : Err)
  deriving DecidableEq, Repr

def FX.toVal : FX → Val
  | .errJoin s => cloVal 151 0 [.ref s]
  | .reraise e => cloVal 151 1 [.err e]

def FX.id (l : FX) : Nat := 2 * valToNat l.toVal + 1

def FX.fn (l : FX) : Fn := .user l.id

def FX.ofId? (id : Nat) : Option FX :=
  if isLibId id then
    match (cloOfId id).bind ofCloVal with
    | some (151, 0, [.ref s]) => some (.errJoin s)
    | some (151, 1, [.err e]) => some (.reraise e)
    | _ => none
  else none

/-- `joinAll` (the second half of `cancelAllAndJoin`). -/
def joinAllIO (s : Nat) : IO := .flatMap (.pure .unit) (PT.thenJoinAll s).fn

/-- The fixed closures; `none` = the v3.7.1 closure. -/
def fixedCall (id : Nat) (arg : Val) : Option UserResult :=
  match FX.ofId? id with
  | some (.errJoin s) =>
    match arg with
    | .err e => some { out := .prog (.flatMap (joinAllIO s) (FX.reraise e).fn) }
    | _ => none
  | some (.reraise e) => some { out := .prog (.error e) }
  | none =>
    match PT.ofId? id, arg with
    | some (.k3 as f p s), .ref q =>
      some { out := .prog (.onCancel
        (.handleErrorWith (.flatMap (traverseIO f p s q (listOf as)) PT.seqK.fn) (FX.errJoin s).fn)
        (cancelAllAndJoinIO p s)) }
    | some (.ifCan s r), .bool true =>
      some { out := .prog (.flatMap (completeIO r .ocCanceled) (PT.plCancelAll s .none).fn) }
    | _, _ => none

/-- The fixed twin: `e` with the two closures above replaced. -/
def fixedEnv (e : UserEnv) : UserEnv where
  call id arg refs := (fixedCall id arg).getD (e.call id arg refs)
  callV id arg v := (fixedCall id arg).getD (e.callV id arg v)

end CatsEffectInLean.Model.ParTraverse
