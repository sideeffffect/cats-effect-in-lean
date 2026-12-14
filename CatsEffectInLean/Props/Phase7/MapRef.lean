import CatsEffectInLean.Std.MapRef
import CatsEffectInLean.Model.SchedP

/-!
# `MapRef`: sequential specification, access key independence, no lost update (Phase 7, track M)

Model: `CatsEffectInLean/Std/MapRef.lean` (`std/shared/src/main/scala/cats/effect/std/MapRef.scala`,
`MR` below; `K/Ref.scala` = `kernel/shared/src/main/scala/cats/effect/kernel/Ref.scala`; at v3.7.1).
Promises:

* `MR:28-34`: "This is a total map from K to Ref[F, V]." Each key is a `Ref[F, Option[V]]`. The
  `Ref` methods (`K/Ref.scala:35-150`): `get` "Obtains the current value"; `set` "Sets the current
  value to `a`"; `getAndSet` "Replaces the current value with `a`, returning the previous value";
  `update` "Modifies the current value using the supplied update function"; `modify` "Like
  `tryModify` but retries until the update has been successfully made"; `tryUpdate`/`tryModify`
  "Attempts to modify the current value once, returning `false` if another concurrent
  modification completes between the time the variable is read and the time it is set";
  `getAndUpdate` "returns the previous value"; `updateAndGet` "returns the updated value";
  `modifyState`/`tryModifyState` "Update the value of this ref with a state computation".
* `K/Ref.scala:67-77` (`access`): "The setter attempts to modify the contents from the snapshot to
  the new value (and return `true`). If it cannot do this (because the contents changed since
  taking the snapshot), the setter is a noop and returns `false`."
* `MR:522-549` (`MapRefOptionOps`): `unsetKey` = `set(None)`, `setKeyValue(v)` = `set(v.some)`,
  `getAndSetKeyValue(v)` = `getAndSet(v.some)`, `updateKeyValueIfSet(f)` / `modifyKeyValueIfSet(f)`
  apply `f` only to a set value. `withDefaultValue(d)` (`MR:550-551`, `defaultedRef` `MR:449-520`):
  "a Ref[F, V] whose value is `d` when the key is unset; setting `d` unsets the key".
* `MR:36-140`, `MRP:20-33`: all factories build the same total map; the statements quantify over
  all of them (`f ≤ 8`), so they also state that the factories are twins.

## The statements

1. `mrSeqSpec`: one fiber runs a script of operations (all 17, plain or `withDefaultValue`) on one
   `MapRef` of any factory, any shard count `≥ 1`, any initial map, any keys, and records each answer
   (`attempt`) in the trace. User functions are a behaviour table (`BH`): add `n` (`None` counts as
   `0`), unset, `(add n, old)`, raise. `access` is followed either by the setter, or by one `set` of
   the same key to a value other than the snapshot and then the setter. With one fiber the answers
   are fixed by the docs (`seqSpec`). Claim: every run that stops ends `Succeeded(())` with exactly
   the specified trace. Hypothesis: the script has no `access` whose inner `set` is on another key
   (that case is statement 2).
2. `mrAccessKeyIndep`: statement 1 for every script, also `access(k)` then `set` of another key
   `k' ≠ k`, then the setter: the contents of key `k` did not change, so the setter must write and
   return `true` (`K/Ref.scala:67-77`; `ConcurrentHashMap`, `TrieMap`: `true`). Refuted: the lens
   factories (`ofSingleImmutableMap`, `ofShardedImmutableMap` with both keys in one shard) return
   `false` (bug record `bugs/CE-0130.yaml`).
3. `mrNoLostUpdate`: key `k` is set to `a0`; fibers run one increment operation each (`update`,
   `modify`, `getAndUpdate`, `updateAndGet`, `modifyState`, and the `try*` forms; the function adds
   `1`, or raises); the parent cancels, joins and cedes, and every fiber ends (`AllEnded`); then the
   root reads key `k`. Claim on every run that stops (all schedules, preemption included): the root
   ends `Succeeded(Some(fin))` with `a0 + okJoined ≤ fin ≤ a0 + okOps` (no lost update, no double
   update; a raised function writes nothing).

`mrXV v` is statement X with mirror variant `v` (`mrX = mrXV 0`); the variants are the decision 63
battery (`Proofs/Phase7/MapRefBattery*.lean`).

## Harness privacy

The harness closures (`SQ`, namespace 131; `NL`, 133) are odd ids; the behaviour closures (`BH`, 132,
even ids) are the only user code of the environment `envB`. A user function never receives the
`MapRef` (Scala: `f` gets the value).
-/

namespace CatsEffectInLean.Props.Phase7.MapRef

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Codec
open CatsEffectInLean.Std.MapRef (opIO factoryIO)

/-- Harness namespaces (track M: 130..139). -/
def sns : Nat := 131
def bns : Nat := 132
def nns : Nat := 133

/-- The error of a raising behaviour (user code). -/
def bErr : Err := { code := 13200001 }

/-- An ill-typed harness call (never in a well-typed run). -/
def hErr : Err := { code := 13100001, kind := .fatal }

/-! ## Behaviours (user code with no handle; namespace 132, even ids) -/

/-- The user functions of the statements. -/
inductive BH where
  /-- `None => Some(n)`, `Some(a) => Some(a + n)`; on a plain value `a => a + n`. -/
  | add (n : Nat)
  /-- `_ => None`. -/
  | del
  /-- `x => (add n x, x)`. -/
  | modAdd (n : Nat)
  /-- `_ => throw bErr`. -/
  | raise
  deriving DecidableEq, Repr

def BH.toVal : BH → Val
  | .add n => cloVal bns 0 [.nat n]
  | .del => cloVal bns 1 []
  | .modAdd n => cloVal bns 2 [.nat n]
  | .raise => cloVal bns 3 []

def BH.ofFields : Nat → List Val → Option BH
  | 0, [.nat n] => some (.add n)
  | 1, [] => some .del
  | 2, [.nat n] => some (.modAdd n)
  | 3, [] => some .raise
  | _, _ => none

def BH.id (l : BH) : Nat := 2 * valToNat l.toVal
def BH.fn (l : BH) : Val := .fn l.id

def BH.ofId? (id : Nat) : Option BH :=
  if id % 2 == 0 then
    match (cloOfId id).bind ofCloVal with
    | some (k, tag, fs) => if k == bns then BH.ofFields tag fs else none
    | none => none
  else none

/-- `add n` on a value (`None` counts as `0`). -/
def addV (n : Nat) : Val → Option Val
  | .none => some (.some (.nat n))
  | .some (.nat a) => some (.some (.nat (a + n)))
  | .nat a => some (.nat (a + n))
  | _ => none

def BH.call (h : BH) (arg : Val) : UserResult :=
  let bad : UserResult := { out := .throw hErr }
  match h with
  | .add n => match addV n arg with
    | some x => { out := .ret x }
    | none => bad
  | .del => { out := .ret .none }
  | .modAdd n => match addV n arg with
    | some x => { out := .ret (.pair x arg) }
    | none => bad
  | .raise => { out := .throw bErr }

/-! ## The sequential harness of statements 1 and 2 (namespace 131) -/

/-- One operation of a script: `mapRef(k)` (or `mapRef.withDefaultValue(dv)(k)` when `d = .some dv`)
`.<op i>(arg)`. For `access` (`i = 7`), `arg = pair s inner`: `s` the value for the setter, `inner`
`.none` (the setter at once) or `.some (pair (.nat k') w)` (first `set(w)` on key `k'`, same `d`). -/
structure SOp where
  i : Nat
  k : Nat
  d : Val
  arg : Val
  deriving DecidableEq, Repr

def SOp.toVal (o : SOp) : Val := .pair (.nat o.i) (.pair (.nat o.k) (.pair o.d o.arg))
def SOp.ofVal : Val → Option SOp
  | .pair (.nat i) (.pair (.nat k) (.pair d a)) => some ⟨i, k, d, a⟩
  | _ => none

def lst (x : Val) : List Val := (unlistV x).getD []
def sopsV (ops : List SOp) : Val := listV (ops.map SOp.toVal)
def sopsOf (v : Val) : List SOp := (lst v).filterMap SOp.ofVal

/-- The answer record of one operation (the `attempt` result). -/
def ansV (x : Val) : Val := .pair (.nat sns) x

inductive SQ where
  /-- `mapRef => run the script`. -/
  | go (ops : Val)
  /-- `x => record x; the rest`. -/
  | record (m : Nat) (rest : Val)
  /-- `x => record x; the inner set (if any); the setter`: after `access`. -/
  | accK (m k : Nat) (d s inner rest : Val)
  /-- `y => record y; the setter`: after the inner set. -/
  | accI (m : Nat) (setter s rest : Val)
  deriving DecidableEq, Repr

def SQ.toVal : SQ → Val
  | .go ops => cloVal sns 0 [ops]
  | .record m rest => cloVal sns 1 [.fn m, rest]
  | .accK m k d s inner rest => cloVal sns 2 [.fn m, .nat k, d, s, inner, rest]
  | .accI m setter s rest => cloVal sns 3 [.fn m, setter, s, rest]

def SQ.ofFields : Nat → List Val → Option SQ
  | 0, [ops] => some (.go ops)
  | 1, [.fn m, rest] => some (.record m rest)
  | 2, [.fn m, .nat k, d, s, inner, rest] => some (.accK m k d s inner rest)
  | 3, [.fn m, setter, s, rest] => some (.accI m setter s rest)
  | _, _ => none

def SQ.id (l : SQ) : Nat := 2 * valToNat l.toVal + 1
def SQ.fn (l : SQ) : Fn := .user l.id

def SQ.ofId? (id : Nat) : Option SQ :=
  if isLibId id then
    match (cloOfId id).bind ofCloVal with
    | some (k, tag, fs) => if k == sns then SQ.ofFields tag fs else none
    | none => none
  else none

/-- The rest of a script on `MapRef` `m`; at the end `IO.unit` (the root result). -/
def seqIO (m : Nat) : List SOp → IO
  | o :: rest =>
    if o.i == 7 then
      match o.arg with
      | .pair s inner => .flatMap (.attempt (opIO 7 m o.k o.d .unit)) (SQ.accK m o.k o.d s inner (sopsV rest)).fn
      | _ => .error hErr
    else .flatMap (.attempt (opIO o.i m o.k o.d o.arg)) (SQ.record m (sopsV rest)).fn
  | [] => .pure .unit

/-- `setter(s)`, recorded. -/
def setterIO (m : Nat) (setter s rest : Val) : IO :=
  match setter with
  | .fn sid => .flatMap (.attempt (.flatMap (.pure s) (.user sid))) (SQ.record m rest).fn
  | _ => .error hErr

def SQ.call (h : SQ) (arg : Val) : UserResult :=
  let bad : UserResult := { out := .throw hErr }
  match h, arg with
  | .go ops, .fn m => { out := .prog (seqIO m (sopsOf ops)) }
  | .record m rest, x => { effects := [.emit (ansV x)], out := .prog (seqIO m (sopsOf rest)) }
  | .accK m _ _ _ _ rest, .left e => { effects := [.emit (ansV (.left e))], out := .prog (seqIO m (sopsOf rest)) }
  | .accK m _ d s inner rest, .right (.pair x setter) =>
    { effects := [.emit (ansV (.right x))],
      out := .prog (match inner with
        | .some (.pair (.nat k') w) => .flatMap (.attempt (opIO 1 m k' d w)) (SQ.accI m setter s rest).fn
        | _ => setterIO m setter s rest) }
  | .accI m setter s rest, y => { effects := [.emit (ansV y)], out := .prog (setterIO m setter s rest) }
  | _, _ => bad

/-- The sequential root: factory `f` (shard count `n`, initial entries `init`), then the script. -/
def seqProg (f n : Nat) (init : List (Nat × Nat)) (ops : List SOp) (v : Nat := 0) : IO :=
  .flatMap (factoryIO f n (init.map fun (k, a) => .pair (.nat k) (.nat a)) v) (SQ.go (sopsV ops)).fn

/-! ## The sequential specification -/

/-- The state: the set keys and their values (an association list). -/
abbrev St := List (Nat × Nat)

def St.get (σ : St) (k : Nat) : Option Nat := σ.lookup k
def St.del (σ : St) (k : Nat) : St := σ.filter (·.1 != k)
def St.put (σ : St) (k a : Nat) : St := (k, a) :: σ.del k

/-- The value of key `k` as the `Ref` sees it: `Option[V]`, or `V` with a default. -/
def view (σ : St) (k : Nat) (d : Val) : Option Val :=
  match d with
  | .unit => some (match σ.get k with | some a => .some (.nat a) | none => .none)
  | .some (.nat dv) => some (.nat ((σ.get k).getD dv))
  | _ => none

/-- Write `x` (as the `Ref` sees it) to key `k`. -/
def write (σ : St) (k : Nat) (d x : Val) : Option St :=
  match d, x with
  | .unit, .none => some (σ.del k)
  | .unit, .some (.nat a) => some (σ.put k a)
  | .some (.nat dv), .nat a => some (if a == dv then σ.del k else σ.put k a)
  | _, _ => none

/-- `f(x)` of a behaviour: the result, or `none` when it raises (`bErr`); `.none` outer: ill-typed. -/
def app (f : Val) (x : Val) : Option (Option Val) :=
  match f with
  | .fn id =>
    match BH.ofId? id with
    | some .raise => some none
    | some b => match (b.call x).out with
      | .ret y => some (some y)
      | _ => none
    | none => none
  | _ => none

/-- The trace of one operation (its answer records, oldest first) and the new state; `none` for an
ill-typed or out-of-domain operation (`MR:522-549`, `K/Ref.scala:35-150`). -/
def stepSpec (σ : St) (o : SOp) : Option (List Val × St) :=
  let ok (x : Val) : Val := .right x
  let er : Val := .left (.err bErr)
  let k := o.k
  let d := o.d
  let dOk : Bool := match d with | .unit => true | .some (.nat _) => true | _ => false
  if !dOk || (o.i ≥ 12 && d != .unit) then none else
  match view σ k d with
  | none => none
  | some cur =>
    match o.i with
    | 0 => some ([ansV (ok cur)], σ)
    | 1 => (write σ k d o.arg).map fun σ' => ([ansV (ok .unit)], σ')
    | 2 => (write σ k d o.arg).map fun σ' => ([ansV (ok cur)], σ')
    -- `update`, `tryUpdate`, `getAndUpdate`, `updateAndGet`: `f(cur)` is the new value
    | 3 | 5 | 8 | 9 =>
      match app o.arg cur with
      | some none => some ([ansV er], σ)
      | some (some n) => (write σ k d n).map fun σ' =>
        ([ansV (ok (match o.i with | 3 => .unit | 5 => .bool true | 8 => cur | _ => n))], σ')
      | none => none
    -- `modify`, `tryModify`, `modifyState`, `tryModifyState`: `f(cur) = (new, b)`
    | 4 | 6 | 10 | 11 =>
      match app o.arg cur with
      | some none => some ([ansV er], σ)
      | some (some (.pair n b)) => (write σ k d n).map fun σ' =>
        ([ansV (ok (if o.i == 4 || o.i == 10 then b else .some b))], σ')
      | _ => none
    -- `access`: the snapshot, then (an inner `set` of the same key to another value, `false`) or
    -- (no inner operation: the setter writes, `true`); the inner `set` of another key `k'`: the
    -- contents of `k` did not change, the setter writes, `true` (statement 2)
    | 7 =>
      match o.arg with
      | .pair s .none => (write σ k d s).map fun σ' => ([ansV (ok cur), ansV (ok (.bool true))], σ')
      | .pair s (.some (.pair (.nat k') w)) =>
        match write σ k' d w with
        | some σ1 =>
          if k' == k then
            (if view σ1 k d == some cur then none
             else some ([ansV (ok cur), ansV (ok .unit), ansV (ok (.bool false))], σ1))
          else (write σ1 k d s).map fun σ' =>
            ([ansV (ok cur), ansV (ok .unit), ansV (ok (.bool true))], σ')
        | none => none
      | _ => none
    | 12 => some ([ansV (ok .unit)], σ.del k)
    | 13 => match o.arg with
      | .nat a => some ([ansV (ok .unit)], σ.put k a)
      | _ => none
    | 14 => match o.arg with
      | .nat a => some ([ansV (ok cur)], σ.put k a)
      | _ => none
    | 15 =>
      match σ.get k with
      | none => some ([ansV (ok .unit)], σ)
      | some a =>
        match app o.arg (.nat a) with
        | some none => some ([ansV er], σ)
        | some (some (.nat a')) => some ([ansV (ok .unit)], σ.put k a')
        | _ => none
    | 16 =>
      match σ.get k with
      | none => some ([ansV (ok .none)], σ)
      | some a =>
        match app o.arg (.nat a) with
        | some none => some ([ansV er], σ)
        | some (some (.pair (.nat a') b)) => some ([ansV (ok (.some b))], σ.put k a')
        | _ => none
    | _ => none

/-- The trace (oldest first) and the final state of a script from `σ`. -/
def seqSpec : St → List SOp → Option (List Val × St)
  | σ, [] => some ([], σ)
  | σ, o :: rest =>
    match stepSpec σ o with
    | some (t, σ') =>
      match seqSpec σ' rest with
      | some (t', fin) => some (t ++ t', fin)
      | none => none
    | none => none

/-- `access` with an inner `set` of another key (statement 2 only). -/
def SOp.cross (o : SOp) : Bool :=
  o.i == 7 && (match o.arg with
    | .pair _ (.some (.pair (.nat k') _)) => k' != o.k
    | _ => false)

/-- The initial state of factory `f`: the entries for `ofSingleImmutableMap`/`inSingleImmutableMap`
(distinct keys), else empty. -/
def initSt (f : Nat) (init : List (Nat × Nat)) : St := if f == 5 || f == 6 then init else []

/-- A valid factory input: `f ≤ 8`; a shard count `≥ 1` (`ofShardedImmutableMap`: `n < 1` raises,
`MR:75`, `:94`); distinct initial keys. -/
def FacOK (f n : Nat) (init : List (Nat × Nat)) : Prop := f ≤ 8 ∧ 1 ≤ n ∧ (init.map (·.1)).Nodup

instance (f n : Nat) (init : List (Nat × Nat)) : Decidable (FacOK f n init) := by
  unfold FacOK; infer_instance

/-! ## Environments and runs -/

/-- The behaviour environment: harness closures, behaviours; any other user id throws. -/
def behavedU : UserEnv where
  call id a _ := match SQ.ofId? id with
    | some h => h.call a
    | none => match BH.ofId? id with
      | some h => h.call a
      | none => { out := .throw hErr }
  callV id a _ := match SQ.ofId? id with
    | some h => h.call a
    | none => match BH.ofId? id with
      | some h => h.call a
      | none => { out := .throw hErr }

def envB : UserEnv := CatsEffectInLean.Std.MapRef.env behavedU

/-- The final state: `fuel` micro-steps of the preemptive scheduler with choices `cs`. -/
def runOn (e : UserEnv) (p : IO) (fuel : Nat) (cs : List PChoice) : Sched CounterMask :=
  runSchedStateP {} counterMaskModel e fuel cs (Sched.init counterMaskModel p)

/-- The trace, oldest first. -/
def outOf {M : Type} (s : Sched M) : List Val := s.liveHeap.out.reverse

/-! ## The harness of statement 3 (namespace 133) -/

/-- One fiber of statement 3: increment operation `i` on the key (`add 1`, `modAdd 1`), or with a
raising function (`raises`). -/
structure IncUse where
  i : Nat
  raises : Bool
  deriving DecidableEq, Repr

/-- The increment operations: `update`, `modify`, `tryUpdate`, `tryModify`, `getAndUpdate`,
`updateAndGet`, `modifyState`, `tryModifyState`. -/
def IncUse.valid (u : IncUse) : Bool := [3, 4, 5, 6, 8, 9, 10, 11].contains u.i

/-- A `try*` operation (it may fail under contention, `K/Ref.scala:82-90`). -/
def IncUse.isTry (u : IncUse) : Bool := [5, 6, 11].contains u.i

def IncUse.fnV (u : IncUse) : Val :=
  if u.raises then BH.raise.fn else if [4, 6, 10, 11].contains u.i then (BH.modAdd 1).fn else (BH.add 1).fn

def IncUse.toVal (u : IncUse) : Val := .pair (.nat u.i) (.bool u.raises)
def IncUse.ofVal : Val → Option IncUse
  | .pair (.nat i) (.bool r) => some ⟨i, r⟩
  | _ => none

/-- One step of the parent. -/
inductive Act where
  | cancel (j : Nat)
  | join (j : Nat)
  | cede
  deriving DecidableEq, Repr

def Act.toVal : Act → Val
  | .cancel j => .pair (.nat 0) (.nat j)
  | .join j => .pair (.nat 1) (.nat j)
  | .cede => .pair (.nat 2) .unit

def Act.ofVal : Val → Option Act
  | .pair (.nat 0) (.nat j) => some (.cancel j)
  | .pair (.nat 1) (.nat j) => some (.join j)
  | .pair (.nat 2) .unit => some .cede
  | _ => none

def usesV (us : List IncUse) : Val := listV (us.map IncUse.toVal)
def actsV (as : List Act) : Val := listV (as.map Act.toVal)
def usesOf (v : Val) : List IncUse := (lst v).filterMap IncUse.ofVal
def actsOf (v : Val) : List Act := (lst v).filterMap Act.ofVal

inductive NL where
  /-- `mapRef => mapRef(k).setKeyValue(a0) *> start the uses`. -/
  | afterNew (k a0 : Nat) (uses acts : Val)
  /-- `_ => start the uses, then the acts`. -/
  | afterInit (m k : Nat) (uses acts : Val)
  /-- `fiber => …`: the next use started. -/
  | started (m k : Nat) (rest fs acts : Val)
  /-- `_ => the rest of the acts`. -/
  | afterAct (m k : Nat) (fs acts : Val)
  deriving DecidableEq, Repr

def NL.toVal : NL → Val
  | .afterNew k a0 us as => cloVal nns 0 [.nat k, .nat a0, us, as]
  | .afterInit m k us as => cloVal nns 1 [.fn m, .nat k, us, as]
  | .started m k rest fs as => cloVal nns 2 [.fn m, .nat k, rest, fs, as]
  | .afterAct m k fs as => cloVal nns 3 [.fn m, .nat k, fs, as]

def NL.ofFields : Nat → List Val → Option NL
  | 0, [.nat k, .nat a0, us, as] => some (.afterNew k a0 us as)
  | 1, [.fn m, .nat k, us, as] => some (.afterInit m k us as)
  | 2, [.fn m, .nat k, rest, fs, as] => some (.started m k rest fs as)
  | 3, [.fn m, .nat k, fs, as] => some (.afterAct m k fs as)
  | _, _ => none

def NL.id (l : NL) : Nat := 2 * valToNat l.toVal + 1
def NL.fn (l : NL) : Fn := .user l.id

def NL.ofId? (id : Nat) : Option NL :=
  if isLibId id then
    match (cloOfId id).bind ofCloVal with
    | some (k, tag, fs) => if k == nns then NL.ofFields tag fs else none
    | none => none
  else none

/-- The acts of the parent, in view `w`; at the end `mapRef(k).get` (the root result). -/
def actsIO (m k : Nat) (fs : List Val) (w : View) : List Act → IO
  | .cancel j :: rest =>
    match fs[j]? with
    | some (.fiber t) => .flatMap (IO.cancelOf t (w.outcome t)) (NL.afterAct m k (listV fs) (actsV rest)).fn
    | _ => actsIO m k fs w rest
  | .join j :: rest =>
    match fs[j]? with
    | some (.fiber t) => .flatMap (IO.joinOf t (w.outcome t)) (NL.afterAct m k (listV fs) (actsV rest)).fn
    | _ => actsIO m k fs w rest
  | .cede :: rest => .flatMap .cede (NL.afterAct m k (listV fs) (actsV rest)).fn
  | [] => opIO 0 m k .unit .unit

/-- Start the next use, or go on to the acts. -/
def startNext (m k : Nat) (us : List IncUse) (fs : List Val) (as : List Act) (w : View) : IO :=
  match us with
  | u :: rest => .flatMap (.start (opIO u.i m k .unit u.fnV)) (NL.started m k (usesV rest) (listV fs) (actsV as)).fn
  | [] => actsIO m k fs w as

def NL.call (h : NL) (arg : Val) (w : View) : UserResult :=
  let bad : UserResult := { out := .throw hErr }
  match h, arg with
  | .afterNew k a0 us as, .fn m => { out := .prog (.flatMap (opIO 13 m k .unit (.nat a0)) (NL.afterInit m k us as).fn) }
  | .afterInit m k us as, _ => { out := .prog (startNext m k (usesOf us) [] (actsOf as) w) }
  | .started m k rest fs as, .fiber t => { out := .prog (startNext m k (usesOf rest) (lst fs ++ [.fiber t]) (actsOf as) w) }
  | .afterAct m k fs as, _ => { out := .prog (actsIO m k (lst fs) w (actsOf as)) }
  | _, _ => bad

/-- The test program of statement 3. -/
def nluProg (f n : Nat) (k a0 : Nat) (us : List IncUse) (as : List Act) (v : Nat := 0) : IO :=
  .flatMap (factoryIO f n [] v) (NL.afterNew k a0 (usesV us) (actsV as)).fn

/-- The environment of statement 3: the `NL` closures and the behaviours. -/
def nlU : UserEnv where
  call id a refs := match NL.ofId? id with
    | some h => h.call a { refs }
    | none => match BH.ofId? id with
      | some h => h.call a
      | none => { out := .throw hErr }
  callV id a w := match NL.ofId? id with
    | some h => h.call a w
    | none => match BH.ofId? id with
      | some h => h.call a
      | none => { out := .throw hErr }

def envN : UserEnv := CatsEffectInLean.Std.MapRef.env nlU

def AllEnded (n : Nat) (as : List Act) : Prop := ∀ j < n, Act.join j ∈ as ∨ Act.cancel j ∈ as

/-- The increments that can happen (functions that do not raise). -/
def okOps (us : List IncUse) : Nat := (us.filter fun u => !u.raises).length

/-- The increments that must have happened: joined, never canceled, not `try*`, not raising. -/
def okJoined (us : List IncUse) (as : List Act) : Nat :=
  (us.zipIdx.filter fun (u, j) =>
    !u.raises && !u.isTry && decide (Act.join j ∈ as) && !decide (Act.cancel j ∈ as)).length

/-! ## Statements -/

/-- Statement 1 with variant `v`. -/
def mrSeqSpecV (v : Nat) : Prop :=
  ∀ (f n : Nat) (init : List (Nat × Nat)) (ops : List SOp) (t : List Val) (fin : St),
    FacOK f n init → (∀ o ∈ ops, o.cross = false) →
    seqSpec (initSt f init) ops = some (t, fin) →
    ∀ (fuel : Nat) (cs : List PChoice) (h : Summary),
      (runOn envB (seqProg f n init ops v) fuel cs).halt = some h →
      h = .done (.succeeded .unit) ∧ outOf (runOn envB (seqProg f n init ops v) fuel cs) = t

/-- Statement 2 with variant `v`: statement 1 for every script (`access` across keys too). -/
def mrAccessKeyIndepV (v : Nat) : Prop :=
  ∀ (f n : Nat) (init : List (Nat × Nat)) (ops : List SOp) (t : List Val) (fin : St),
    FacOK f n init →
    seqSpec (initSt f init) ops = some (t, fin) →
    ∀ (fuel : Nat) (cs : List PChoice) (h : Summary),
      (runOn envB (seqProg f n init ops v) fuel cs).halt = some h →
      h = .done (.succeeded .unit) ∧ outOf (runOn envB (seqProg f n init ops v) fuel cs) = t

/-- Statement 3 with variant `v`. -/
def mrNoLostUpdateV (v : Nat) : Prop :=
  ∀ (f n k a0 : Nat) (us : List IncUse) (as : List Act), f ≤ 8 → 1 ≤ n →
    (∀ u ∈ us, u.valid = true) → AllEnded us.length as →
    ∀ (fuel : Nat) (cs : List PChoice) (h : Summary),
      (runOn envN (nluProg f n k a0 us as v) fuel cs).halt = some h →
      ∃ fin, h = .done (.succeeded (.some (.nat fin))) ∧
        a0 + okJoined us as ≤ fin ∧ fin ≤ a0 + okOps us

def mrSeqSpec : Prop := mrSeqSpecV 0
def mrAccessKeyIndep : Prop := mrAccessKeyIndepV 0
def mrNoLostUpdate : Prop := mrNoLostUpdateV 0

end CatsEffectInLean.Props.Phase7.MapRef
