import CatsEffectInLean.Std.Dequeue

/-!
# `Dequeue`: fixed twin of CE-0148 (variant 71; not Cats Effect code; Phase 8, track N9)

`D` = `std/shared/src/main/scala/cats/effect/std/Dequeue.scala`, `Q` =
`std/shared/src/main/scala/cats/effect/std/Queue.scala`, both at `v3.7.1`.

CE-0148: `BoundedDequeue._take` (`D:208-212`) releases the next offerer whenever it takes an element
and an offerer waits. `Queue.AbstractQueue#take` (`Q:437-446`) releases it only if the take made
room for it (`Q:441`: `if (size - 1 < capacity)`); otherwise it keeps the offerers
("if we haven't made enough space for a new offerer, don't disturb the water", `Q:440`).

Variant `vFixedZero = 71` is `possible_fix` (b) of `bugs/CE-0148.yaml`: the `D:208-212` case of
`_take` with the check of `Q:441`. Everything else is the variant-0 mirror (`Std/Dequeue.lean`
is not changed): the environment `fixEnv u` runs the closure `DL.takeMod` of a variant-71 object
here, and every other closure (also `takeMod` of any other variant) as `Dequeue.env u` does.
`71` is above every battery `vcode` (at most `64`) and differs from `vFixed = 50` and
`vFixedTakeN = 70`; `opIO` treats it as variant 0.
-/

namespace CatsEffectInLean.Std.DequeueFixedZero

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Codec
open CatsEffectInLean.Std.Dequeue

/-- The fixed twin of CE-0148. -/
def vFixedZero : Nat := 71

/-- The variant of dequeue object `o` (`none`: not a dequeue object). -/
def variantOf (o : Nat) : Option Nat := (objOf? o).map fun (_, _, v) => v

/-- `takeMod` of variant 71: `D:208-212` with the check of `Q:441`. Other cases as variant 0. -/
def fixedTakeMod (o : Nat) (bk : Bool) (t m p : Nat) (arg : Val) (v : View) : UserResult :=
  match stateOf v o with
  | some (cap, s, st) =>
    if st.queue.nonEmpty then
      let (rest, ma) := pop bk st.queue
      match ma, st.offerers with
      | some a, _ :: _ =>
        -- `Q:441`: release the next offerer only if it can now put its element
        if st.size - 1 < cap then call (.takeMod o bk t m p) arg v
        else modRet s { st with queue := rest, size := st.size - 1 } (dPure a)
      | _, _ => call (.takeMod o bk t m p) arg v
    else call (.takeMod o bk t m p) arg v
  | none => call (.takeMod o bk t m p) arg v

/-- Run closure `id` with the fixed `takeMod` for variant-71 objects. -/
def fixCall? (id : Nat) (arg : Val) (v : View) : Option UserResult :=
  match DL.ofId? id with
  | some (.takeMod o bk t m p) =>
    if variantOf o == some vFixedZero then some (fixedTakeMod o bk t m p arg v)
    else call? id arg v
  | _ => call? id arg v

/-- The environment of `Dequeue.env u` with the fixed twin for variant-71 objects. -/
def fixEnv (u : UserEnv) : UserEnv where
  call id arg refs := ((fixCall? id arg { refs }).getD (u.callV id arg { refs }))
  callV id arg v := ((fixCall? id arg v).getD (u.callV id arg v))

end CatsEffectInLean.Std.DequeueFixedZero
