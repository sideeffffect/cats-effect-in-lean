import CatsEffectInLean.Std.Hotswap
import CatsEffectInLean.Model.SchedP
import CatsEffectInLean.Model.WellFormed

/-!
# `std.NonEmptyHotswap` / `std.Hotswap`: properties (Phase 7, track H)

Mirror: `Std/Hotswap.lean`. `NH` = `std/shared/src/main/scala/cats/effect/std/NonEmptyHotswap.scala`,
`HS` = `std/shared/src/main/scala/cats/effect/std/Hotswap.scala`, at `v3.7.1`.

## Promise

Scaladoc (`NH:23-50`, `:56-78`, `HS:22-88`, read in context):

> A concurrent data structure that exposes a linear sequence of `R` resources as a single
> `Resource` in `F` without accumulation. [...] The newly acquired resource is returned and is
> released either when the `NonEmptyHotswap` is finalized or upon the next call to `swap`,
> whichever occurs first. (diagram: `r2 acquired`, then `r1 released`)
>
> `swap`: Allocates a new resource and closes the previous one. [...] In any case, no resources
> will be leaked. [...] To access the current resource, use `get`, which guarantees that it will
> not be released while it is being used. If `swap` is called after the lifetime of the
> `NonEmptyHotswap` is over, it will raise an error, but will ensure that all resources are
> finalized before returning.
>
> `get`: Gets the current resource. The returned resource is guaranteed to be available for the
> duration of the returned resource.
>
> `Hotswap#clear`: Pops and runs the finalizer of the current resource, if it exists. [...]
> Calling `clear` after the lifetime of this `Hotswap` results in an error.

## Test program (harness, closures `HH`, namespace 102, not public)

Inputs: the factory `kind` (`0` `NonEmptyHotswap(res 0)`, `1` `NonEmptyHotswap.empty`, `2`
`Hotswap.create`, `3` `Hotswap(res 0)`), user programs `as`, `rels`, `bs`, fiber scripts `fs`
(lists of ops), cancel indices `cs`, late ops `late`.

* Resource `j` = `Resource.applyFull(poll => poll(as[j]).map(_ => (i, rel)))` with a fresh
  instance number `i` (ghost: `acq i` is logged), and `rel = ec => markRel(i) *> rels[j]`
  (`rel i` logged). For `kind = 1` a `swap` gets `res j .map(Some(_))` (its `R` is an `Option`).
* Op `swap j`, `get k` (`get.use(lease k)`), `getOpt k` (`getOpt.use(lease k)`; for `Hotswap` the
  same as `get`), `clear`. `kind = 0` skips `getOpt` and `clear` (they do not type-check).
  `lease k = r => IO.uncancelable(poll => enter(r) *> poll(bs[k].attempt).onCancel(leave(r)) *> leave(r))`;
  `leave` returns `r`. Each op runs as `op.attempt`, and the fiber logs `(tag, result)`.
* The root: cells (`Ref` 0 instances, 1 lease counts, 2 the log, 3 the saved hotswap, 4 the
  phase), `factory.use(h => save(h) *> start one fiber per script *> cancel cs *> join all *>
  phase := 1)`, then the late ops on the saved hotswap (tag 99), then `()`.
* The release marker logs `901` if a lease on the instance is open, `902` if the phase is `0`
  and no other instance is live; `enter` logs `900` if the instance was released.

User code gets no handle (`WellFormed` with `H0 = []`); the library is the `IO.never` closures.
Schedules: every `PChoice` list and every fuel.

## Statements (`hsXV v` = statement X with mirror variant `v`)

1. `hsReleaseOnce`: in every state, each instance has at most one release.
2. `hsNoLeak`: if the root is done, each acquired instance has exactly one release.
3. `hsLeaseSafe`: the log never has `900` or `901`.
4. `hsNoDeadlock` (all user programs `IO.pure`): every stopped run is `Succeeded(())`; every late
   op result is the documented error (`swap`, `clear`: "Cannot swap after finalization"; `get`,
   `getOpt`: "Hotswap already finalized"); every fiber op result is `Right` (a `Hotswap#swap` may
   also give `NoSuchElementException`, see the wiki).
5. `hsSwapOrder` (`as` pure, no `clear` in the scripts, no cancels): the log never has `902`.
6. `hsSeqSpec` (one fiber script, all user programs pure, no late ops): the run ends `Succeeded(())`
   and the log equals the sequential spec `seqLog`.
-/

namespace CatsEffectInLean.Props.Phase7.Hotswap

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Codec
open CatsEffectInLean.Std.Hotswap (HL)

/-- The namespace of the harness closures (track H: 100..109). -/
def hns : Nat := 102

/-- The ops of a script (Lean data; `opVal` is the closure field). -/
inductive Op where
  | swap (j : Nat)
  | get (k : Nat)
  | getOpt (k : Nat)
  | clear
  deriving DecidableEq, Repr

def Op.toVal : Op → Val
  | .swap j => .pair (.nat 0) (.nat j)
  | .get k => .pair (.nat 1) (.nat k)
  | .getOpt k => .pair (.nat 2) (.nat k)
  | .clear => .nat 3

def Op.ofVal? : Val → Option Op
  | .pair (.nat 0) (.nat j) => some (.swap j)
  | .pair (.nat 1) (.nat k) => some (.get k)
  | .pair (.nat 2) (.nat k) => some (.getOpt k)
  | .nat 3 => some .clear
  | _ => none

/-- The list in a value (`[]` for another shape). -/
def lst (x : Val) : List Val := (unlistV x).getD []

/-- The harness lambdas. -/
inductive HH where
  /-- The thunk that allocates `Ref` 0-4. -/
  | newCells
  /-- `_ => factory.use(useFn).flatMap(afterUse)`. -/
  | afterCells (kind v : Nat) (fs cs late : Val)
  /-- `h => save(h) *> ...` (the `use` function). -/
  | useFn (kind : Nat) (fs cs : Val)
  /-- The thunk of `save(h)` (`Ref` 3). -/
  | save (h : Val)
  /-- `_ => start fiber i ...`. -/
  | startK (kind : Nat) (h : Val) (i : Nat) (fs fibs cs : Val)
  /-- `f => ...`: fiber `i` started as `f`. -/
  | gotF (kind : Nat) (h : Val) (i : Nat) (fs fibs cs : Val)
  /-- `_ => ...` after a cancel. -/
  | afterCancel (fibs cs : Val)
  /-- `_ => ...` after a join. -/
  | afterJoin (rest : Val)
  /-- The thunk of `phase := 1`. -/
  | setPhase
  /-- `x => log((tag, x)) *> run the rest`. -/
  | recK (kind : Nat) (h : Val) (tag : Nat) (rest : Val)
  /-- The thunk that appends `x` to the log. -/
  | logThunk (x : Val)
  /-- `_ => run the rest of the ops`. -/
  | nextOps (kind : Nat) (h : Val) (tag : Nat) (rest : Val)
  /-- The thunk that reads the saved hotswap (`Ref` 3). -/
  | readSaved
  /-- `_ => late ops on the saved hotswap`. -/
  | afterUse (kind : Nat) (late : Val)
  /-- `h => run the late ops`. -/
  | lateK (kind : Nat) (late : Val)
  /-- `lease k`. -/
  | lease (k : Nat)
  /-- `poll => enter(r) *> ...`. -/
  | lBody (k : Nat) (r : Val)
  /-- `_ => poll(bs[k].attempt).onCancel(leave(r)) *> leave(r)`. -/
  | lEnter (k : Nat) (r : Val) (m p : Nat)
  /-- `_ => leave(r)`. -/
  | lDone (r : Val)
  /-- The thunk of `enter(r)`. -/
  | enter (r : Val)
  /-- The thunk of `leave(r)` (returns `r`). -/
  | leave (r : Val)
  /-- The `Allocate` function of resource `j`: `poll => poll(as[j]).map(racqK j)`. -/
  | racq (j : Nat)
  /-- `_ => (new instance, rel)`. -/
  | racqK (j : Nat)
  /-- The release function of instance `i` of resource `j`. -/
  | rrel (i j : Nat)
  /-- The thunk of the release marker of instance `i`. -/
  | markRel (i : Nat)
  /-- `_ => rels[j]`. -/
  | relRun (j : Nat)
  deriving DecidableEq, Repr

def HH.toVal : HH → Val
  | .newCells => cloVal hns 0 []
  | .afterCells kind v fs cs late => cloVal hns 1 [.nat kind, .nat v, fs, cs, late]
  | .useFn kind fs cs => cloVal hns 2 [.nat kind, fs, cs]
  | .save h => cloVal hns 3 [h]
  | .startK kind h i fs fibs cs => cloVal hns 4 [.nat kind, h, .nat i, fs, fibs, cs]
  | .gotF kind h i fs fibs cs => cloVal hns 5 [.nat kind, h, .nat i, fs, fibs, cs]
  | .afterCancel fibs cs => cloVal hns 6 [fibs, cs]
  | .afterJoin rest => cloVal hns 7 [rest]
  | .setPhase => cloVal hns 8 []
  | .recK kind h tag rest => cloVal hns 9 [.nat kind, h, .nat tag, rest]
  | .logThunk x => cloVal hns 10 [x]
  | .afterUse kind late => cloVal hns 11 [.nat kind, late]
  | .lateK kind late => cloVal hns 12 [.nat kind, late]
  | .lease k => cloVal hns 13 [.nat k]
  | .lBody k r => cloVal hns 14 [.nat k, r]
  | .lEnter k r m p => cloVal hns 15 [.nat k, r, .poll m p]
  | .lDone r => cloVal hns 16 [r]
  | .enter r => cloVal hns 17 [r]
  | .leave r => cloVal hns 18 [r]
  | .racq j => cloVal hns 19 [.nat j]
  | .racqK j => cloVal hns 20 [.nat j]
  | .rrel i j => cloVal hns 21 [.nat i, .nat j]
  | .markRel i => cloVal hns 22 [.nat i]
  | .relRun j => cloVal hns 23 [.nat j]
  | .nextOps kind h tag rest => cloVal hns 24 [.nat kind, h, .nat tag, rest]
  | .readSaved => cloVal hns 25 []

def HH.ofFields : Nat → List Val → Option HH
  | 0, [] => some .newCells
  | 1, [.nat kind, .nat v, fs, cs, late] => some (.afterCells kind v fs cs late)
  | 2, [.nat kind, fs, cs] => some (.useFn kind fs cs)
  | 3, [h] => some (.save h)
  | 4, [.nat kind, h, .nat i, fs, fibs, cs] => some (.startK kind h i fs fibs cs)
  | 5, [.nat kind, h, .nat i, fs, fibs, cs] => some (.gotF kind h i fs fibs cs)
  | 6, [fibs, cs] => some (.afterCancel fibs cs)
  | 7, [rest] => some (.afterJoin rest)
  | 8, [] => some .setPhase
  | 9, [.nat kind, h, .nat tag, rest] => some (.recK kind h tag rest)
  | 10, [x] => some (.logThunk x)
  | 11, [.nat kind, late] => some (.afterUse kind late)
  | 12, [.nat kind, late] => some (.lateK kind late)
  | 13, [.nat k] => some (.lease k)
  | 14, [.nat k, r] => some (.lBody k r)
  | 15, [.nat k, r, .poll m p] => some (.lEnter k r m p)
  | 16, [r] => some (.lDone r)
  | 17, [r] => some (.enter r)
  | 18, [r] => some (.leave r)
  | 19, [.nat j] => some (.racq j)
  | 20, [.nat j] => some (.racqK j)
  | 21, [.nat i, .nat j] => some (.rrel i j)
  | 22, [.nat i] => some (.markRel i)
  | 23, [.nat j] => some (.relRun j)
  | 24, [.nat kind, h, .nat tag, rest] => some (.nextOps kind h tag rest)
  | 25, [] => some .readSaved
  | _, _ => none

def HH.id (l : HH) : Nat := 2 * valToNat l.toVal + 1
def HH.fn (l : HH) : Fn := .user l.id

def HH.ofId? (id : Nat) : Option HH :=
  if isLibId id then
    match (cloOfId id).bind ofCloVal with
    | some (k, tag, fs) => if k == hns then HH.ofFields tag fs else none
    | none => none
  else none

/-- The code of resource `j` (`UEnv.resOf`). -/
def resCode (j : Nat) : Val := cloVal hns 50 [.nat j]

/-- The `Res` of resource `j`: `Allocate(racq j)` (`Resource.applyFull`, `R:879-880`). -/
def harnessResOf (c : Val) : Option Resource.Res :=
  match ofCloVal c with
  | some (k, 50, [.nat j]) => if k == hns then some (.allocate (.user (HH.racq j).id)) else none
  | _ => none

/-- The `UEnv` of the statements over the dispatcher one level down. -/
def mkU (lower : UserEnv) : ResourceUse.UEnv :=
  { r := { user := lower,
           bind := Std.Hotswap.bindH (fun _ _ => .error Std.Hotswap.illErr),
           acquire := fun _ => .error Std.Hotswap.illErr,
           release := fun _ _ => .error Std.Hotswap.illErr },
    resOf := Std.Hotswap.resOfH harnessResOf }

/-! ## Cells -/

/-- A natural number in a value (`0` otherwise). -/
def natOf : Val → Nat
  | .nat x => x
  | _ => 0

/-- The instances (`Ref` 0): `pair (nat j) (nat releases)`. -/
def instances (refs : List Val) : List Val := lst (refs.getD 0 .unit)
/-- The lease counts (`Ref` 1). -/
def leases (refs : List Val) : List Val := lst (refs.getD 1 .unit)
/-- The log (`Ref` 2). -/
def logOf (refs : List Val) : List Val := lst (refs.getD 2 .unit)
/-- The releases of instance `i`. -/
def relCount (refs : List Val) (i : Nat) : Nat :=
  match (instances refs)[i]? with
  | some (.pair _ (.nat n)) => n
  | _ => 0

/-- The instance of a lease value (`nat i` or `some (nat i)`). -/
def instOf? : Val → Option Nat
  | .nat i => some i
  | .some (.nat i) => some i
  | _ => none

/-- Append to the log. -/
def logEff (refs : List Val) (x : Val) : UserEffect := .writeRef 2 (listV (logOf refs ++ [x]))

/-! ## Harness programs -/

/-- The method argument of an op for the hotswap kind (`none`: skipped). -/
def opArg (kind : Nat) : Op → Option Val
  | .swap j => some (.pair (.nat 0) (if kind == 1 then Std.Hotswap.someRes (resCode j) else resCode j))
  | .get k => some (.pair (.nat 1) (.fn (HH.lease k).id))
  | .getOpt k =>
    if kind == 0 then none
    else if kind == 1 then some (.pair (.nat 2) (.fn (HH.lease k).id))
    else some (.pair (.nat 1) (.fn (HH.lease k).id))
  | .clear => if kind == 0 then none else some (.nat 3)

/-- Call the hotswap object `h` with argument `a` (as user code calls a method). -/
def callObj (h a : Val) : IO :=
  match h with
  | .fn id => .flatMap (.pure a) (.user id)
  | _ => .error Std.Hotswap.illErr

/-- Run the ops `ops` on `h`, each as `op.attempt`, logging `(tag, result)`. -/
def runOps (kind : Nat) (h : Val) (tag : Nat) : List Val → IO
  | [] => .pure .unit
  | o :: rest =>
    match (Op.ofVal? o).bind (opArg kind) with
    | some a => .flatMap (.attempt (callObj h a)) (HH.recK kind h tag (listV rest)).fn
    | none => runOps kind h tag rest

/-- Join the fibers `fs` in order, then `phase := 1`. -/
def joinAll (w : View) : List Val → IO
  | .fiber t :: rest => .flatMap (IO.joinOf t (w.outcome t)) (HH.afterJoin (listV rest)).fn
  | _ :: rest => joinAll w rest
  | [] => .delay HH.setPhase.fn

/-- Cancel the fibers with the indices `cs` (out of range: skipped), then join all. -/
def cancelThenJoin (w : View) (fibs : List Val) : List Val → IO
  | .nat c :: rest =>
    match fibs[c]? with
    | some (.fiber t) => .flatMap (IO.cancelOf t (w.outcome t)) (HH.afterCancel (listV fibs) (listV rest)).fn
    | _ => cancelThenJoin w fibs rest
  | _ :: rest => cancelThenJoin w fibs rest
  | [] => joinAll w fibs

/-- Start fiber `i` (or go on to the cancels). -/
def startF (kind : Nat) (w : View) (h : Val) (i : Nat) (fs fibs cs : List Val) : IO :=
  match fs[i]? with
  | some ops => .flatMap (.start (runOps kind h i (lst ops))) (HH.gotF kind h i (listV fs) (listV fibs) (listV cs)).fn
  | none => cancelThenJoin w fibs cs

/-- The hotswap of a `use` argument (`Hotswap.apply` gives `(hotswap, r)`). -/
def hsOfArg (kind : Nat) (x : Val) : Val :=
  if kind == 3 then match x with | .pair h _ => h | _ => x else x

/-- Run a harness closure. `as`, `rels`, `bs`: user programs. -/
def HH.call (as rels bs : List IO) (h : HH) (arg : Val) (w : View) : UserResult :=
  let bad : UserResult := { out := .throw Std.Hotswap.illErr }
  match h, arg with
  | .newCells, _ =>
    { effects := [.allocRef (listV []), .allocRef (listV []), .allocRef (listV []), .allocRef .unit,
        .allocRef (.nat 0)], out := .ret .unit }
  | .afterCells kind v fs cs late, _ =>
    { out := .prog (.flatMap (Std.Hotswap.useIO kind v (resCode 0) (HH.useFn kind fs cs).id)
        (HH.afterUse kind late).fn) }
  | .useFn kind fs cs, x =>
    let hv := hsOfArg kind x
    { out := .prog (.flatMap (.delay (HH.save hv).fn) (HH.startK kind hv 0 fs (listV []) cs).fn) }
  | .save hv, _ => { effects := [.writeRef 3 hv], out := .ret .unit }
  | .startK kind hv i fs fibs cs, _ => { out := .prog (startF kind w hv i (lst fs) (lst fibs) (lst cs)) }
  | .gotF kind hv i fs fibs cs, .fiber f =>
    { out := .prog (startF kind w hv (i + 1) (lst fs) (lst fibs ++ [.fiber f]) (lst cs)) }
  | .afterCancel fibs cs, _ => { out := .prog (cancelThenJoin w (lst fibs) (lst cs)) }
  | .afterJoin rest, _ => { out := .prog (joinAll w (lst rest)) }
  | .setPhase, _ => { effects := [.writeRef 4 (.nat 1)], out := .ret .unit }
  | .recK kind hv tag rest, x =>
    { out := .prog (.flatMap (.delay (HH.logThunk (.pair (.nat tag) x)).fn) (HH.nextOps kind hv tag rest).fn) }
  | .nextOps kind hv tag rest, _ => { out := .prog (runOps kind hv tag (lst rest)) }
  | .logThunk x, _ => { effects := [logEff w.refs x], out := .ret .unit }
  | .afterUse kind late, _ => { out := .prog (.flatMap (.delay HH.readSaved.fn) (HH.lateK kind late).fn) }
  | .readSaved, _ => { out := .ret (w.refs.getD 3 .unit) }
  | .lateK kind late, hv => { out := .prog (runOps kind hv 99 (lst late)) }
  | .lease k, r => { out := .prog (.uncancelable (HH.lBody k r).fn) }
  | .lBody k r, .poll m p => { out := .prog (.flatMap (.delay (HH.enter r).fn) (HH.lEnter k r m p).fn) }
  | .lEnter k r m p, _ =>
    { out := .prog (.flatMap (.onCancel (IO.applyPoll (.attempt (bs.getD k (.pure .unit))) m p)
        (.delay (HH.leave r).fn)) (HH.lDone r).fn) }
  | .lDone r, _ => { out := .prog (.delay (HH.leave r).fn) }
  | .enter r, _ =>
    match instOf? r with
    | some i =>
      let ls := leases w.refs
      let es := [UserEffect.writeRef 1 (listV (ls.set i (.nat (natOf (ls.getD i (.nat 0)) + 1))))]
      { effects := es ++ (if relCount w.refs i ≥ 1 then [logEff w.refs (.nat 900)] else []), out := .ret .unit }
    | none => { out := .ret .unit }
  | .leave r, _ =>
    match instOf? r with
    | some i =>
      let ls := leases w.refs
      { effects := [.writeRef 1 (listV (ls.set i (.nat (natOf (ls.getD i (.nat 0)) - 1))))], out := .ret r }
    | none => { out := .ret r }
  | .racq j, .poll m p => { out := .prog (.map (IO.applyPoll (as.getD j (.pure .unit)) m p) (HH.racqK j).fn) }
  | .racqK j, _ =>
    let insts := instances w.refs
    let i := insts.length
    { effects := [.writeRef 0 (listV (insts ++ [.pair (.nat j) (.nat 0)])),
        .writeRef 1 (listV (leases w.refs ++ [.nat 0])), logEff w.refs (.pair (.nat 201) (.nat i))],
      out := .ret (.pair (.nat i) (Resource.RelFn.user (HH.rrel i j).id).toVal) }
  | .rrel i j, _ => { out := .prog (.flatMap (.delay (HH.markRel i).fn) (HH.relRun j).fn) }
  | .markRel i, _ =>
    let insts := instances w.refs
    let n := relCount w.refs i
    let live : Nat → Bool := fun i' => i' != i && relCount w.refs i' == 0
    let otherLive := (List.range insts.length).any live
    let flags : List Val :=
      (if natOf ((leases w.refs).getD i (.nat 0)) > 0 then [.nat 901] else []) ++
      (if natOf (w.refs.getD 4 (.nat 0)) == 0 && !otherLive then [.nat 902] else [])
    let entry := match insts[i]? with | some (.pair jv _) => .pair jv (.nat (n + 1)) | _ => .unit
    { effects := [.writeRef 0 (listV (insts.set i entry)),
        .writeRef 2 (listV (logOf w.refs ++ flags ++ [.pair (.nat 202) (.nat i)]))], out := .ret .unit }
  | .relRun j, _ => { out := .prog (rels.getD j (.pure .unit)) }
  | _, _ => bad

/-! ## Environment and run -/

/-- The test program. -/
def prog (kind : Nat) (fs : List (List Op)) (cs : List Nat) (late : List Op) (v : Nat := 0) : IO :=
  .flatMap (.delay HH.newCells.fn)
    (HH.afterCells kind v (listV (fs.map fun ops => listV (ops.map Op.toVal))) (listV (cs.map .nat))
      (listV (late.map Op.toVal))).fn

/-- The harness closures, then user code `u`. -/
def harness (as rels bs : List IO) (u : UserEnv) : UserEnv where
  call id arg refs :=
    match HH.ofId? id with
    | some h => h.call as rels bs arg { refs }
    | none => u.call id arg refs
  callV id arg w :=
    match HH.ofId? id with
    | some h => h.call as rels bs arg w
    | none => u.callV id arg w

/-- The user environment of the statements: the mirror (with `Semaphore`, `Bracket`, `Resource`),
the harness, then user code. -/
def env (as rels bs : List IO) (u : UserEnv) : UserEnv :=
  Std.Hotswap.env mkU (harness as rels bs u)

/-- The final state: `fuel` micro-steps of the preemptive scheduler with choices `sch`. -/
def run (kind : Nat) (as rels bs : List IO) (fs : List (List Op)) (cs : List Nat) (late : List Op)
    (u : UserEnv) (fuel : Nat) (sch : List PChoice) (v : Nat := 0) : Sched CounterMask :=
  runSchedStateP {} counterMaskModel (env as rels bs u) fuel sch
    (Sched.init counterMaskModel (prog kind fs cs late v))

/-- The library of the statements: the `IO.never` closures only (as track V, `supLib`). -/
def isNeverClo (id : Nat) : Bool :=
  if isLibId id then
    match (cloOfId id).bind ofCloVal with
    | some (k, tag, fs) =>
      if k == Timeout.ns then
        match Timeout.TLam.ofFields tag fs with
        | some .neverBody | some (.neverUnc _) | some (.neverSel _ _ _) | some .constNever => true
        | _ => false
      else false
    | none => false
  else false

@[reducible] def hsLib : Lib := Lib.idFree isNeverClo

/-- The user programs are well-formed (decision 27). -/
def AllWF (as rels bs : List IO) (u : UserEnv) : Prop :=
  ∀ p ∈ as ++ rels ++ bs, WellFormed hsLib [] (env as rels bs u) p

/-! ## Observations -/

def refsOf {M : Type} (s : Sched M) : List Val := s.liveHeap.refs

/-- The log of a state. -/
def logS {M : Type} (s : Sched M) : List Val := logOf (refsOf s)

/-- The number of instances. -/
def instCount {M : Type} (s : Sched M) : Nat := (instances (refsOf s)).length

/-- The releases of instance `i`. -/
def rels {M : Type} (s : Sched M) (i : Nat) : Nat := relCount (refsOf s) i

/-- A program is `IO.pure x`. -/
def IsPure (p : IO) : Prop := ∃ x, p = .pure x

/-- The ops that the harness runs for `kind` (the skipped ops removed). -/
def runOpsOf (kind : Nat) (ops : List Op) : List Op := ops.filter fun o => (opArg kind o).isSome

/-- The documented result of a late op (after the close). -/
def lateResult : Op → Val
  | .swap _ | .clear => .left (.err Std.Hotswap.iseSwap)
  | .get _ | .getOpt _ => .left (.err Std.Hotswap.iseGet)

/-- The results with tag `t` in a log, in order. -/
def resultsOf (t : Nat) : List Val → List Val
  | .pair (.nat t') x :: rest => if t' == t then x :: resultsOf t rest else resultsOf t rest
  | _ :: rest => resultsOf t rest
  | [] => []

/-- A fiber op result allowed by statement 4. -/
def fiberOk (kind : Nat) : Val → Bool
  | .right _ => true
  | .left (.err e) => kind ≥ 2 && e == Std.Hotswap.nseErr
  | _ => false

/-- The sequential spec of statement 6 (one fiber, all user programs pure): the log. State: the
current instance (`none` = no resource, `Option` kinds), the next instance number. -/
def seqLog (kind : Nat) (ops : List Op) : List Val :=
  let acqE (i : Nat) : Val := .pair (.nat 201) (.nat i)
  let relE (i : Nat) : Val := .pair (.nat 202) (.nat i)
  let leaseV (cur : Option Nat) : Val :=
    if kind == 0 then .nat (cur.getD 0)
    else match cur with | some i => .some (.nat i) | none => .none
  let init : List Val × Option Nat × Nat :=
    if kind == 0 || kind == 3 then ([acqE 0], some 0, 1) else ([], none, 0)
  let step (st : List Val × Option Nat × Nat) (o : Op) : List Val × Option Nat × Nat :=
    let (lg, cur, n) := st
    let relOld : List Val := match cur with | some c => [relE c] | none => []
    match o with
    | .swap _ =>
      let res : Val := if kind ≥ 2 then .right (.nat n) else .right .unit
      (lg ++ [acqE n] ++ relOld ++ [.pair (.nat 0) res], some n, n + 1)
    | .get _ | .getOpt _ => (lg ++ [.pair (.nat 0) (.right (leaseV cur))], cur, n)
    -- the release marker logs `902` (phase 0, no other live instance) before `rel`
    | .clear =>
      let flagged : List Val := match cur with | some c => [.nat 902, relE c] | none => []
      (lg ++ flagged ++ [.pair (.nat 0) (.right .unit)], none, n)
  let (lg, cur, _) := (runOpsOf kind ops).foldl step init
  lg ++ (match cur with | some c => [relE c] | none => [])

/-! ## Statements (with a mirror variant `v`; `v = 0` is Cats Effect v3.7.1) -/

/-- Statement 1: each instance is released at most once, in every state. -/
def hsReleaseOnceV (v : Nat) : Prop :=
  ∀ (u : UserEnv) (kind : Nat) (as rels' bs : List IO) (fs : List (List Op)) (cs : List Nat)
    (late : List Op), AllWF as rels' bs u →
    ∀ (fuel : Nat) (sch : List PChoice) (i : Nat),
      rels (run kind as rels' bs fs cs late u fuel sch v) i ≤ 1

/-- Statement 2: if the root is done, every acquired instance was released exactly once. -/
def hsNoLeakV (v : Nat) : Prop :=
  ∀ (u : UserEnv) (kind : Nat) (as rels' bs : List IO) (fs : List (List Op)) (cs : List Nat)
    (late : List Op), AllWF as rels' bs u →
    ∀ (fuel : Nat) (sch : List PChoice) (oc : Outcome),
      (run kind as rels' bs fs cs late u fuel sch v).halt = some (.done oc) →
      ∀ i < instCount (run kind as rels' bs fs cs late u fuel sch v),
        rels (run kind as rels' bs fs cs late u fuel sch v) i = 1

/-- Statement 3: no lease sees a released instance, and no release starts while a lease on the
instance is open. -/
def hsLeaseSafeV (v : Nat) : Prop :=
  ∀ (u : UserEnv) (kind : Nat) (as rels' bs : List IO) (fs : List (List Op)) (cs : List Nat)
    (late : List Op), AllWF as rels' bs u →
    ∀ (fuel : Nat) (sch : List PChoice),
      .nat 900 ∉ logS (run kind as rels' bs fs cs late u fuel sch v) ∧
      .nat 901 ∉ logS (run kind as rels' bs fs cs late u fuel sch v)

/-- Statement 4 (CE-0100): all user programs pure; every stopped run is `Succeeded(())`, the late
ops give the documented errors, the fiber ops succeed. -/
def hsNoDeadlockV (v : Nat) : Prop :=
  ∀ (u : UserEnv) (kind : Nat) (as rels' bs : List IO) (fs : List (List Op)) (cs : List Nat)
    (late : List Op), AllWF as rels' bs u → kind ≤ 3 →
    (∀ p ∈ as ++ rels' ++ bs, IsPure p) →
    ∀ (fuel : Nat) (sch : List PChoice) (h : Summary),
      (run kind as rels' bs fs cs late u fuel sch v).halt = some h →
      h = .done (.succeeded .unit) ∧
      resultsOf 99 (logS (run kind as rels' bs fs cs late u fuel sch v)) =
        (runOpsOf kind late).map lateResult ∧
      ∀ t < fs.length, ∀ x ∈ resultsOf t (logS (run kind as rels' bs fs cs late u fuel sch v)),
        fiberOk kind x = true

/-- Statement 5: `as` pure, no `clear` in the scripts, no cancels: every release before the end of
the `use` body happens while another instance is live. -/
def hsSwapOrderV (v : Nat) : Prop :=
  ∀ (u : UserEnv) (kind : Nat) (as rels' bs : List IO) (fs : List (List Op)) (late : List Op),
    AllWF as rels' bs u → (∀ p ∈ as, IsPure p) → (∀ ops ∈ fs, Op.clear ∉ ops) →
    ∀ (fuel : Nat) (sch : List PChoice),
      .nat 902 ∉ logS (run kind as rels' bs fs [] late u fuel sch v)

/-- Statement 6: one fiber script, all user programs pure, no late ops: the run ends
`Succeeded(())` with the sequential log. -/
def hsSeqSpecV (v : Nat) : Prop :=
  ∀ (u : UserEnv) (kind : Nat) (as rels' bs : List IO) (ops : List Op),
    AllWF as rels' bs u → kind ≤ 3 → (∀ p ∈ as ++ rels' ++ bs, IsPure p) →
    ∀ (fuel : Nat) (sch : List PChoice) (h : Summary),
      (run kind as rels' bs [ops] [] [] u fuel sch v).halt = some h →
      h = .done (.succeeded .unit) ∧
      logS (run kind as rels' bs [ops] [] [] u fuel sch v) = seqLog kind ops

def hsReleaseOnce : Prop := hsReleaseOnceV 0
def hsNoLeak : Prop := hsNoLeakV 0
def hsLeaseSafe : Prop := hsLeaseSafeV 0
def hsNoDeadlock : Prop := hsNoDeadlockV 0
def hsSwapOrder : Prop := hsSwapOrderV 0
def hsSeqSpec : Prop := hsSeqSpecV 0

end CatsEffectInLean.Props.Phase7.Hotswap
