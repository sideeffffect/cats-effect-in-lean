import CatsEffectInLean.Std.AtomicCell
import CatsEffectInLean.Model.SchedP
import CatsEffectInLean.Model.WellFormed

/-!
# `AtomicCell`: sequential specification, exclusive effects, no lost update, twins (Phase 7, track A)

Model: `CatsEffectInLean/Std/AtomicCell.lean` (`std/shared/src/main/scala/cats/effect/std/AtomicCell.scala`,
`AC` below, at v3.7.1). Promises:

* `AC:24-28`: "A synchronized, concurrent, mutable reference. Provides safe concurrent access and
  modification of its contents, by ensuring only one fiber can operate on them at the time. Thus,
  all operations except `get` may semantically block the calling fiber."
* The method docs (`AC:50-112`): `get` "Obtains the current value"; `set` "Sets the current value to
  `a`"; `update` "Modifies the current value using the supplied update function"; `evalUpdate` "Like
  `update` but using an effectual function; which is guaranteed to run only once"; `modify`/
  `evalModify` "Like `update`/`evalUpdate` but allows the update function to return an output value";
  `getAndUpdate`/`evalGetAndUpdate` "returns the previous value"; `updateAndGet`/`evalUpdateAndGet`
  "returns the updated value"; `getAndSet` "Replaces the current value with `a`, returning the
  previous value".
* `AC:117-133`: `of` and `empty` ("Initializes the `AtomicCell` using the provided value" / "using
  the default empty value of the provided `Monoid`") for every `Concurrent[F]`: the two
  implementations (`k = 0` `AsyncImpl`, `k = 1` `ConcurrentImpl`) must behave the same.

## The statements

1. `acSeqSpec`: one fiber runs a script of operations on one cell (made by `of` or `empty`, either
   implementation) and records each answer (`attempt`) in the trace. The update functions are a
   behaviour table (`BH`): pure `a ↦ a + n` / `a ↦ (a + n, a)` / raise, and effects that emit a
   marker, cede `j` times, then return or raise. With one fiber the answers are fixed by the docs
   (`seqSpec`). Claim: every run that stops ends `Succeeded(final value)` with exactly the specified
   trace (answers, and one marker per effect run: "guaranteed to run only once").
2. `acExclusive`: for all user code (`UserOK`: well-formed, only public library closures), all
   fibers, cancels and schedules: at most one `counted` effect of an `eval*` operation runs at any
   time (a counter cell `(running, highest)` that only the harness holds, as `Semaphore`'s
   `counted`). Claim on every reachable state: `highest ≤ 1`.
3. `acNoLostUpdate`: fibers run increment operations (`+1`; behaviours: succeed, raise, cancel
   themselves inside the effect) and readers (`get`, `r + 1` times); the parent cancels, joins and
   cedes, and every fiber ends (`AllEnded`); then the root reads the cell and runs one more
   `evalUpdate` (the lock must be free). Claim on every run that stops: the root ends `Succeeded(fin)`
   with `init + okJoined ≤ fin ≤ init + okOps` (no lost update, no double update, a raised or canceled
   effect writes nothing); every joined, never canceled operation whose behaviour succeeds ends
   `Succeeded` and one that raises ends `Errored` with the same error; each reader's values are
   non-decreasing and between `init` and `fin`.
4. `acTwin`: `AsyncImpl` and `ConcurrentImpl` give the same root results and traces: for all user
   code, every halt of one (fuel, schedule) is a halt of the other with the same trace (both
   directions).

`acXV v` is statement X with mirror variant `v` (`acX = acXV 0`); the variants are the decision 63
battery (`Proofs/Phase7/AtomicCellBattery.lean`).

## Harness privacy

The counter cell is `Ref` 0 (allocated first; no later cell gets id 0, and user code never receives
it). The harness closures (`HS`, namespace 111; `SQ`, 112) are odd ids outside the statement library
`acLib`, so `WellFormed` (decision 58) keeps user code from naming them. The behaviour closures (`BH`,
namespace 113, even ids) are only in the environments of statements 1 and 3, which have no other
user code. User code may make and use its own cells, mutexes, semaphores (public operations) and the
`Bracket` combinators. A user closure never receives the cell of the harness (Scala: `f` gets the
value, not the cell).
-/

namespace CatsEffectInLean.Props.Phase7.AtomicCell

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Codec
open CatsEffectInLean.Std.AtomicCell (AL opIO ofIO emptyIO)

/-- Harness namespaces (track A: 110..119). -/
def hns : Nat := 111
def sns : Nat := 112
def bns : Nat := 113

/-- The error of a raising behaviour (user code). -/
def bErr : Err := { code := 11300001 }

/-- An ill-typed harness call (never in a well-typed run). -/
def hErr : Err := { code := 11100001, kind := .fatal }

/-! ## Behaviours (user code with no handle; namespace 113, even ids) -/

/-- `md`: 0 `IO.pure(a + n)`, 1 `IO.pure((a + n, a))`, 2 `IO.raiseError(bErr)`, 3 `IO.canceled`. -/
inductive BH where
  /-- `a => a + n`. -/
  | addP (n : Nat)
  /-- `a => (a + n, a)`. -/
  | modP (n : Nat)
  /-- `a => throw bErr`. -/
  | raiseP
  /-- `a => mark *> cede^j *> <md>`. -/
  | effFn (j n md : Nat)
  /-- `_ => cede^j *> <md>` with the argument `a`. -/
  | effStep (j n md : Nat) (a : Val)
  /-- The thunk that emits the marker `(113, 0)`. -/
  | mark
  deriving DecidableEq, Repr

def BH.toVal : BH → Val
  | .addP n => cloVal bns 0 [.nat n]
  | .modP n => cloVal bns 1 [.nat n]
  | .raiseP => cloVal bns 2 []
  | .effFn j n md => cloVal bns 3 [.nat j, .nat n, .nat md]
  | .effStep j n md a => cloVal bns 4 [.nat j, .nat n, .nat md, a]
  | .mark => cloVal bns 5 []

def BH.ofFields : Nat → List Val → Option BH
  | 0, [.nat n] => some (.addP n)
  | 1, [.nat n] => some (.modP n)
  | 2, [] => some .raiseP
  | 3, [.nat j, .nat n, .nat md] => some (.effFn j n md)
  | 4, [.nat j, .nat n, .nat md, a] => some (.effStep j n md a)
  | 5, [] => some .mark
  | _, _ => none

def BH.id (l : BH) : Nat := 2 * valToNat l.toVal
def BH.fn (l : BH) : Fn := .user l.id

def BH.ofId? (id : Nat) : Option BH :=
  if id % 2 == 0 then
    match (cloOfId id).bind ofCloVal with
    | some (k, tag, fs) => if k == bns then BH.ofFields tag fs else none
    | none => none
  else none

/-- The marker that an effect emits when it starts. -/
def markV : Val := .pair (.nat bns) (.nat 0)

def BH.call (h : BH) (arg : Val) : UserResult :=
  let bad : UserResult := { out := .throw hErr }
  match h, arg with
  | .addP n, .nat a => { out := .ret (.nat (a + n)) }
  | .modP n, .nat a => { out := .ret (.pair (.nat (a + n)) (.nat a)) }
  | .raiseP, _ => { out := .throw bErr }
  | .effFn j n md, a => { out := .prog (.flatMap (.delay BH.mark.fn) (BH.effStep j n md a).fn) }
  | .effStep (j + 1) n md a, _ => { out := .prog (.flatMap .cede (BH.effStep j n md a).fn) }
  | .effStep 0 n md (.nat a), _ =>
    if md == 0 then { out := .prog (.pure (.nat (a + n))) }
    else if md == 1 then { out := .prog (.pure (.pair (.nat (a + n)) (.nat a))) }
    else if md == 2 then { out := .prog (.error bErr) }
    else { out := .prog .canceled }
  | .mark, _ => { effects := [.emit markV], out := .ret .unit }
  | _, _ => bad

/-! ## The harness of statements 2-4 (namespace 111) -/

/-- What one fiber does. -/
inductive Use where
  /-- `cell.<op i>(arg)` (`arg`: a value, or `.fn f`). -/
  | op (i : Nat) (arg : Val)
  /-- `cell.<op i>(cnt(g))`: an `eval*` operation whose effect is user `g`, counted. -/
  | counted (i g : Nat)
  /-- `r + 1` reads `cell.get`, `cede` between, each recorded as `(111, (1, (j, x)))`. -/
  | reader (r : Nat)
  deriving DecidableEq, Repr

def Use.toVal : Use → Val
  | .op i a => .pair (.nat 0) (.pair (.nat i) a)
  | .counted i g => .pair (.nat 1) (.pair (.nat i) (.fn g))
  | .reader r => .pair (.nat 2) (.nat r)

def Use.ofVal : Val → Option Use
  | .pair (.nat 0) (.pair (.nat i) a) => some (.op i a)
  | .pair (.nat 1) (.pair (.nat i) (.fn g)) => some (.counted i g)
  | .pair (.nat 2) (.nat r) => some (.reader r)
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

def lst (x : Val) : List Val := (unlistV x).getD []
def usesV (us : List Use) : Val := listV (us.map Use.toVal)
def actsV (as : List Act) : Val := listV (as.map Act.toVal)
def usesOf (v : Val) : List Use := (lst v).filterMap Use.ofVal
def actsOf (v : Val) : List Act := (lst v).filterMap Act.ofVal

/-- The trace record of `join j` with outcome `oc`. -/
def joinRecV (j : Nat) (oc : Val) : Val := .pair (.nat hns) (.pair (.nat 0) (.pair (.nat j) oc))

/-- The trace record of a read `x` by fiber `j`. -/
def readRecV (j : Nat) (x : Val) : Val := .pair (.nat hns) (.pair (.nat 1) (.pair (.nat j) x))

/-- The factory: `of(init)` (`fac = 0`) or `empty` with `M.empty = init` (`fac = 1`). -/
def factoryIO (k fac : Nat) (init : Val) (v : Nat) : IO :=
  if fac == 0 then ofIO k init v else emptyIO k init v

/-- The harness closures. `c` is the cell object id. -/
inductive HS where
  /-- The thunk that allocates `Ref` 0, the counter `(running, highest)`. -/
  | newCells
  /-- `_ => factory.flatMap(afterCell)`. -/
  | afterCells (k fac : Nat) (init : Val) (v : Nat) (uses acts : Val)
  /-- `cell => start the uses, then the acts`. -/
  | afterCell (uses acts : Val)
  /-- `fiber => …`: the next use started. -/
  | started (c : Nat) (j : Nat) (rest fs acts : Val)
  /-- `_ => the rest of the acts`. -/
  | afterAct (c : Nat) (fs acts : Val)
  /-- `oc => record (j, oc); the rest of the acts`. -/
  | joined (c : Nat) (fs : Val) (j : Nat) (acts : Val)
  /-- `x => cell.evalUpdate(a => IO.pure(a)).as(x)` (the final read `x`; the lock must be free). -/
  | final (c : Nat)
  /-- `a => IO.pure(a)`. -/
  | idE
  /-- `x => record (j, x); if (r == 0) IO.unit else IO.cede *> readMore`. -/
  | readRec (c j r : Nat)
  /-- `_ => reader (c, j, r)`. -/
  | readMore (c j r : Nat)
  /-- `a => IO.uncancelable(cntBody g a)`: the counted effect. -/
  | cnt (g : Nat)
  /-- `poll => enter *> cntIn`. -/
  | cntBody (g : Nat) (a : Val)
  /-- `_ => poll(IO.pure(a).flatMap(g)).attempt.onCancel(exit).flatMap(cntOut)`. -/
  | cntIn (g : Nat) (a : Val) (m p : Nat)
  /-- `x => exit *> rethrow(x)`. -/
  | cntOut
  /-- `_ => x.liftTo[IO]`. -/
  | rethrow (x : Val)
  /-- The thunk of `enter`: `(r, h) => (r + 1, max h (r + 1))` (`Ref` 0). -/
  | enter
  /-- The thunk of `exit`: `(r, h) => (r - 1, h)`. -/
  | exit
  deriving DecidableEq, Repr

def HS.toVal : HS → Val
  | .newCells => cloVal hns 0 []
  | .afterCells k fac init v us as => cloVal hns 1 [.nat k, .nat fac, init, .nat v, us, as]
  | .afterCell us as => cloVal hns 2 [us, as]
  | .started c j rest fs as => cloVal hns 3 [.fn c, .nat j, rest, fs, as]
  | .afterAct c fs as => cloVal hns 4 [.fn c, fs, as]
  | .joined c fs j as => cloVal hns 5 [.fn c, fs, .nat j, as]
  | .final c => cloVal hns 6 [.fn c]
  | .idE => cloVal hns 7 []
  | .readRec c j r => cloVal hns 8 [.fn c, .nat j, .nat r]
  | .readMore c j r => cloVal hns 9 [.fn c, .nat j, .nat r]
  | .cnt g => cloVal hns 10 [.fn g]
  | .cntBody g a => cloVal hns 11 [.fn g, a]
  | .cntIn g a m p => cloVal hns 12 [.fn g, a, .poll m p]
  | .cntOut => cloVal hns 13 []
  | .rethrow x => cloVal hns 14 [x]
  | .enter => cloVal hns 15 []
  | .exit => cloVal hns 16 []

def HS.ofFields : Nat → List Val → Option HS
  | 0, [] => some .newCells
  | 1, [.nat k, .nat fac, init, .nat v, us, as] => some (.afterCells k fac init v us as)
  | 2, [us, as] => some (.afterCell us as)
  | 3, [.fn c, .nat j, rest, fs, as] => some (.started c j rest fs as)
  | 4, [.fn c, fs, as] => some (.afterAct c fs as)
  | 5, [.fn c, fs, .nat j, as] => some (.joined c fs j as)
  | 6, [.fn c] => some (.final c)
  | 7, [] => some .idE
  | 8, [.fn c, .nat j, .nat r] => some (.readRec c j r)
  | 9, [.fn c, .nat j, .nat r] => some (.readMore c j r)
  | 10, [.fn g] => some (.cnt g)
  | 11, [.fn g, a] => some (.cntBody g a)
  | 12, [.fn g, a, .poll m p] => some (.cntIn g a m p)
  | 13, [] => some .cntOut
  | 14, [x] => some (.rethrow x)
  | 15, [] => some .enter
  | 16, [] => some .exit
  | _, _ => none

def HS.id (l : HS) : Nat := 2 * valToNat l.toVal + 1
def HS.fn (l : HS) : Fn := .user l.id

def HS.ofId? (id : Nat) : Option HS :=
  if isLibId id then
    match (cloOfId id).bind ofCloVal with
    | some (k, tag, fs) => if k == hns then HS.ofFields tag fs else none
    | none => none
  else none

/-- The `IO` of reader `j` with `r` reads left. -/
def readIO (c j r : Nat) : IO := .flatMap (opIO 0 c .unit) (HS.readRec c j r).fn

/-- The `IO` of use `u` of fiber `j` on cell `c`. -/
def useIO (c j : Nat) : Use → IO
  | .op i a => opIO i c a
  | .counted i g => opIO i c (.fn (HS.cnt g).id)
  | .reader r => readIO c j r

/-- The acts of the parent, in view `w`; at the end the final read. -/
def actsIO (c : Nat) (fs : List Val) (w : View) : List Act → IO
  | .cancel j :: rest =>
    match fs[j]? with
    | some (.fiber t) => .flatMap (IO.cancelOf t (w.outcome t)) (HS.afterAct c (listV fs) (actsV rest)).fn
    | _ => actsIO c fs w rest
  | .join j :: rest =>
    match fs[j]? with
    | some (.fiber t) => .flatMap (IO.joinOf t (w.outcome t)) (HS.joined c (listV fs) j (actsV rest)).fn
    | _ => actsIO c fs w rest
  | .cede :: rest => .flatMap .cede (HS.afterAct c (listV fs) (actsV rest)).fn
  | [] => .flatMap (opIO 0 c .unit) (HS.final c).fn

/-- Start use `j` (of `us`), or go on to the acts. -/
def startNext (c j : Nat) (us : List Use) (fs : List Val) (as : List Act) (w : View) : IO :=
  match us with
  | u :: rest => .flatMap (.start (useIO c j u)) (HS.started c j (usesV rest) (listV fs) (actsV as)).fn
  | [] => actsIO c fs w as

/-- The counter `(running, highest)` in `Ref` 0. -/
def cntOf (refs : List Val) : Nat × Nat :=
  match refs.getD 0 .unit with
  | .pair (.nat r) (.nat h) => (r, h)
  | _ => (0, 0)

def HS.call (h : HS) (arg : Val) (w : View) : UserResult :=
  let bad : UserResult := { out := .throw hErr }
  match h, arg with
  | .newCells, _ => { effects := [.allocRef (.pair (.nat 0) (.nat 0))], out := .ret .unit }
  | .afterCells k fac init v us as, _ => { out := .prog (.flatMap (factoryIO k fac init v) (HS.afterCell us as).fn) }
  | .afterCell us as, .fn c => { out := .prog (startNext c 0 (usesOf us) [] (actsOf as) w) }
  | .started c j rest fs as, .fiber t =>
    { out := .prog (startNext c (j + 1) (usesOf rest) (lst fs ++ [.fiber t]) (actsOf as) w) }
  | .afterAct c fs as, _ => { out := .prog (actsIO c (lst fs) w (actsOf as)) }
  | .joined c fs j as, oc => { effects := [.emit (joinRecV j oc)], out := .prog (actsIO c (lst fs) w (actsOf as)) }
  | .final c, x => { out := .prog (.map (opIO 5 c (.fn HS.idE.id)) (AL.asK x).fn) }
  | .idE, a => { out := .prog (.pure a) }
  | .readRec c j r, x =>
    { effects := [.emit (readRecV j x)],
      out := .prog (if r == 0 then .pure .unit else .flatMap .cede (HS.readMore c j (r - 1)).fn) }
  | .readMore c j r, _ => { out := .prog (readIO c j r) }
  | .cnt g, a => { out := .prog (.uncancelable (HS.cntBody g a).fn) }
  | .cntBody g a, .poll m p => { out := .prog (.flatMap (.delay HS.enter.fn) (HS.cntIn g a m p).fn) }
  | .cntIn g a m p, _ =>
    { out := .prog (.flatMap (.onCancel (.attempt (IO.applyPoll (.flatMap (.pure a) (.user g)) m p))
        (.delay HS.exit.fn)) HS.cntOut.fn) }
  | .cntOut, x => { out := .prog (.flatMap (.delay HS.exit.fn) (HS.rethrow x).fn) }
  | .rethrow x, _ =>
    match x with
    | .right y => { out := .prog (.pure y) }
    | .left (.err e) => { out := .prog (.error e) }
    | _ => bad
  | .enter, _ =>
    let (r, hh) := cntOf w.refs
    { effects := [.writeRef 0 (.pair (.nat (r + 1)) (.nat (max hh (r + 1))))], out := .ret .unit }
  | .exit, _ =>
    let (r, hh) := cntOf w.refs
    { effects := [.writeRef 0 (.pair (.nat (r - 1)) (.nat hh))], out := .ret .unit }
  | _, _ => bad

/-- The test program of statements 2-4. -/
def prog (k fac : Nat) (init : Val) (us : List Use) (as : List Act) (v : Nat := 0) : IO :=
  .flatMap (.delay HS.newCells.fn) (HS.afterCells k fac init v (usesV us) (actsV as)).fn

/-! ## The sequential harness of statement 1 (namespace 112) -/

/-- One operation of a script: `cell.<op i>(arg)`. -/
structure SOp where
  i : Nat
  arg : Val
  deriving DecidableEq, Repr

def SOp.toVal (o : SOp) : Val := .pair (.nat o.i) o.arg
def SOp.ofVal : Val → Option SOp
  | .pair (.nat i) a => some ⟨i, a⟩
  | _ => none
def sopsV (ops : List SOp) : Val := listV (ops.map SOp.toVal)
def sopsOf (v : Val) : List SOp := (lst v).filterMap SOp.ofVal

/-- The answer record of one operation (the `attempt` result). -/
def ansV (x : Val) : Val := .pair (.nat sns) x

inductive SQ where
  /-- `cell => run the script`. -/
  | go (ops : Val)
  /-- `x => record x; the rest`. -/
  | record (c : Nat) (rest : Val)
  deriving DecidableEq, Repr

def SQ.toVal : SQ → Val
  | .go ops => cloVal sns 0 [ops]
  | .record c rest => cloVal sns 1 [.fn c, rest]

def SQ.id (l : SQ) : Nat := 2 * valToNat l.toVal + 1
def SQ.fn (l : SQ) : Fn := .user l.id

def SQ.ofId? (id : Nat) : Option SQ :=
  if isLibId id then
    match (cloOfId id).bind ofCloVal with
    | some (k, 0, [ops]) => if k == sns then some (.go ops) else none
    | some (k, 1, [.fn c, rest]) => if k == sns then some (.record c rest) else none
    | _ => none
  else none

/-- The rest of a script on cell `c`; at the end, `cell.get` (the root result). -/
def seqIO (c : Nat) : List SOp → IO
  | o :: rest => .flatMap (.attempt (opIO o.i c o.arg)) (SQ.record c (sopsV rest)).fn
  | [] => opIO 0 c .unit

def SQ.call (h : SQ) (arg : Val) : UserResult :=
  match h, arg with
  | .go ops, .fn c => { out := .prog (seqIO c (sopsOf ops)) }
  | .record c rest, x => { effects := [.emit (ansV x)], out := .prog (seqIO c (sopsOf rest)) }
  | _, _ => { out := .throw hErr }

/-- The sequential root. -/
def seqProg (k fac : Nat) (init : Val) (ops : List SOp) (v : Nat := 0) : IO :=
  .flatMap (factoryIO k fac init v) (SQ.go (sopsV ops)).fn

/-! ## The sequential specification -/

/-- The trace of one operation (oldest first: the marker of an effect, then the answer), and the
new value, from the value `a`; `none` for an ill-typed or out-of-domain operation (`AC:50-112`). -/
def stepSpec (a : Nat) (o : SOp) : Option (List Val × Nat) :=
  let ok (x : Val) : Val := .right x
  let er : Val := .left (.err bErr)
  match o.i, o.arg with
  | 0, _ => some ([ansV (ok (.nat a))], a)
  | 1, .nat n => some ([ansV (ok .unit)], n)
  | 10, .nat n => some ([ansV (ok (.nat a))], n)
  | i, .fn f =>
    match BH.ofId? f with
    -- pure functions (`modify`, `update`, `getAndUpdate`, `updateAndGet`)
    | some (.modP n) => if i == 2 then some ([ansV (ok (.nat a))], a + n) else none
    | some (.addP n) =>
      if i == 4 then some ([ansV (ok .unit)], a + n)
      else if i == 6 then some ([ansV (ok (.nat a))], a + n)
      else if i == 8 then some ([ansV (ok (.nat (a + n)))], a + n)
      else none
    | some .raiseP => if i == 2 || i == 4 || i == 6 || i == 8 then some ([ansV er], a) else none
    -- effects (`evalModify`, `evalUpdate`, `evalGetAndUpdate`, `evalUpdateAndGet`): one marker each
    | some (.effFn _ n md) =>
      if md == 2 then
        (if i == 3 || i == 5 || i == 7 || i == 9 then some ([markV, ansV er], a) else none)
      else if md == 1 then
        (if i == 3 then some ([markV, ansV (ok (.nat a))], a + n) else none)
      else if md == 0 then
        (if i == 5 then some ([markV, ansV (ok .unit)], a + n)
        else if i == 7 then some ([markV, ansV (ok (.nat a))], a + n)
        else if i == 9 then some ([markV, ansV (ok (.nat (a + n)))], a + n)
        else none)
      else none
    | _ => none
  | _, _ => none

/-- The trace (oldest first) and the final value of a script from `a`. -/
def seqSpec : Nat → List SOp → Option (List Val × Nat)
  | a, [] => some ([], a)
  | a, o :: rest =>
    match stepSpec a o with
    | some (t, a') =>
      match seqSpec a' rest with
      | some (t', fin) => some (t ++ t', fin)
      | none => none
    | none => none

/-! ## Environments and runs -/

/-- The behaviour environment: harness closures, behaviours; any other user id throws. -/
def behavedU : UserEnv where
  call id a refs := match HS.ofId? id with
    | some h => h.call a { refs }
    | none => match SQ.ofId? id with
      | some h => h.call a
      | none => match BH.ofId? id with
        | some h => h.call a
        | none => { out := .throw hErr }
  callV id a w := match HS.ofId? id with
    | some h => h.call a w
    | none => match SQ.ofId? id with
      | some h => h.call a
      | none => match BH.ofId? id with
        | some h => h.call a
        | none => { out := .throw hErr }

/-- User code `u` with the harness closures (no behaviours: every even id is `u`). -/
def harnessed (u : UserEnv) : UserEnv where
  call id a refs := match HS.ofId? id with
    | some h => h.call a { refs }
    | none => u.call id a refs
  callV id a w := match HS.ofId? id with
    | some h => h.call a w
    | none => u.callV id a w

def envB : UserEnv := CatsEffectInLean.Std.AtomicCell.env behavedU
def envU (u : UserEnv) : UserEnv := CatsEffectInLean.Std.AtomicCell.env (harnessed u)

/-- The final state: `fuel` micro-steps of the preemptive scheduler with choices `cs`. -/
def runOn (e : UserEnv) (p : IO) (fuel : Nat) (cs : List PChoice) : Sched CounterMask :=
  runSchedStateP {} counterMaskModel e fuel cs (Sched.init counterMaskModel p)

/-- The trace, oldest first. -/
def outOf {M : Type} (s : Sched M) : List Val := s.liveHeap.out.reverse

/-- `highest` of the counter. -/
def highest {M : Type} (s : Sched M) : Nat := (cntOf s.liveHeap.refs).2

/-! ## The library of the statements with user code -/

/-- Public: the operations and factories of the mirror (`AL.op*`) with variant 0, the public
operations of `Semaphore`/`Mutex`, the `Bracket` combinators. -/
def acPublic (id : Nat) : Bool :=
  Bracket.isLib id ||
  (match AL.ofId? id with
    | some (.op _ cell _) =>
      match CatsEffectInLean.Std.AtomicCell.cellOf? cell with
      | some (_, _, _, v) => v == 0
      | none => false
    | some (.opNew k _) | some (.opNewEmpty k _) => k ≤ 1
    | _ => false) ||
  (match Semaphore.SL.ofId? id with
    | some (.opNew _) | some (.opAcquireN _ _) | some (.opReleaseN _ _) | some (.opTryAcquireN _ _)
    | some (.opAvailable _) | some (.opCount _) | some (.opPermitUse _ _) => true
    | _ => false) ||
  (match Mutex.ML.ofId? id with
    | some .opNew | some (.opLockUse _ _) => true
    | _ => false)

@[reducible] def acLib : Lib := Lib.idFree acPublic

/-- All user code is well-formed (decision 58) with the public library and no handle at the start. -/
def UserOK (u : UserEnv) : Prop := WellFormed acLib [] (envU u) (.pure .unit)

/-! ## Statement 3 domain: increment operations with behaviours -/

/-- The increment uses of statement 3 (`+1`): `ok` says whether the behaviour succeeds. -/
inductive IncUse where
  /-- `modify(a => (a + 1, a))`/`update(_ + 1)`/`getAndUpdate`/`updateAndGet` (`i` = 2, 4, 6, 8), or
  the same with a raising function (`ok = false`). -/
  | pure (i : Nat) (ok : Bool)
  /-- An `eval*` operation (`i` = 3, 5, 7, 9): the effect cedes `j` times, then `md`: 0 succeeds,
  2 raises, 3 cancels itself. -/
  | eff (i j md : Nat)
  /-- A reader. -/
  | reader (r : Nat)
  deriving DecidableEq, Repr

/-- The `Use` of an increment use. -/
def IncUse.toUse : IncUse → Use
  | .pure i ok => .op i (.fn (if !ok then BH.raiseP.id else if i == 2 then (BH.modP 1).id else (BH.addP 1).id))
  | .eff i j md => .op i (.fn (BH.effFn j 1 (if md == 0 && i == 3 then 1 else md)).id)
  | .reader r => .reader r

/-- The use is in the domain of statement 3. -/
def IncUse.valid : IncUse → Bool
  | .pure i _ => i == 2 || i == 4 || i == 6 || i == 8
  | .eff i _ md => (i == 3 || i == 5 || i == 7 || i == 9) && (md == 0 || md == 2 || md == 3)
  | .reader _ => true

/-- The update succeeds (it may write `+1`). -/
def IncUse.okUpd : IncUse → Bool
  | .pure _ ok => ok
  | .eff _ _ md => md == 0
  | .reader _ => false

/-- The use raises `bErr`. -/
def IncUse.raises : IncUse → Bool
  | .pure _ ok => !ok
  | .eff _ _ md => md == 2
  | .reader _ => false

/-- The use's own code succeeds (an update with a succeeding behaviour, or a reader). -/
def IncUse.succeeds (u : IncUse) : Bool := u.okUpd || (match u with | .reader _ => true | _ => false)

/-- Every fiber `j < n` is joined or canceled by the parent. -/
def AllEnded (n : Nat) (as : List Act) : Prop := ∀ j < n, Act.join j ∈ as ∨ Act.cancel j ∈ as

/-- Fiber `j` is joined and never canceled by the parent. -/
def JoinedOnly (as : List Act) (j : Nat) : Prop := Act.join j ∈ as ∧ Act.cancel j ∉ as

/-- The number of uses with a succeeding update. -/
def okOps (us : List IncUse) : Nat := (us.filter IncUse.okUpd).length

/-- The number of uses with a succeeding update that were joined with `Succeeded`. -/
def okJoined (us : List IncUse) (out : List Val) : Nat :=
  ((us.zipIdx).filter fun (u, j) => u.okUpd && out.any fun r =>
    match r with
    | .pair (.nat 111) (.pair (.nat 0) (.pair (.nat j') (.ocSucceeded _))) => j' == j
    | _ => false).length

/-- The values that reader `j` recorded, oldest first. -/
def readsOf (out : List Val) (j : Nat) : List Val :=
  out.filterMap fun r =>
    match r with
    | .pair (.nat 111) (.pair (.nat 1) (.pair (.nat j') x)) => if j' == j then some x else none
    | _ => none

/-- A list of natural numbers between `lo` and `hi`, non-decreasing. -/
def MonoIn (lo hi : Nat) : List Val → Prop
  | [] => True
  | [.nat x] => lo ≤ x ∧ x ≤ hi
  | .nat x :: .nat y :: rest => lo ≤ x ∧ x ≤ y ∧ MonoIn lo hi (.nat y :: rest)
  | _ => False

/-! ## Statements -/

/-- Statement 1 with variant `v`. -/
def acSeqSpecV (v : Nat) : Prop :=
  ∀ (k fac init : Nat) (ops : List SOp) (t : List Val) (fin : Nat), k ≤ 1 → fac ≤ 1 →
    seqSpec init ops = some (t, fin) →
    ∀ (fuel : Nat) (cs : List PChoice) (h : Summary),
      (runOn envB (seqProg k fac (.nat init) ops v) fuel cs).halt = some h →
      h = .done (.succeeded (.nat fin)) ∧ outOf (runOn envB (seqProg k fac (.nat init) ops v) fuel cs) = t

/-- Statement 2 with variant `v`. -/
def acExclusiveV (v : Nat) : Prop :=
  ∀ (u : UserEnv), UserOK u →
    ∀ (k fac : Nat) (init : Val) (us : List Use) (as : List Act) (fuel : Nat) (cs : List PChoice), k ≤ 1 →
      highest (runOn (envU u) (prog k fac init us as v) fuel cs) ≤ 1

/-- Statement 3 with variant `v`. -/
def acNoLostUpdateV (v : Nat) : Prop :=
  ∀ (k fac init : Nat) (us : List IncUse) (as : List Act), k ≤ 1 → fac ≤ 1 →
    (∀ x ∈ us, x.valid = true) → AllEnded us.length as →
    ∀ (fuel : Nat) (cs : List PChoice) (h : Summary),
      let s := runOn envB (prog k fac (.nat init) (us.map IncUse.toUse) as v) fuel cs
      s.halt = some h →
      ∃ fin, h = .done (.succeeded (.nat fin)) ∧
        init + okJoined us (outOf s) ≤ fin ∧ fin ≤ init + okOps us ∧
        (∀ j x, us[j]? = some x → JoinedOnly as j →
          (x.succeeds = true → ∃ y, joinRecV j (.ocSucceeded y) ∈ outOf s) ∧
          (x.raises = true → joinRecV j (.ocErrored bErr) ∈ outOf s)) ∧
        (∀ j r, us[j]? = some (.reader r) → MonoIn init fin (readsOf (outOf s) j))

/-- Statement 4 with variant `v`: one direction. -/
def acTwinDirV (v k k' : Nat) : Prop :=
  ∀ (u : UserEnv), UserOK u →
    ∀ (fac : Nat) (init : Val) (us : List Use) (as : List Act) (fuel : Nat) (cs : List PChoice) (h : Summary),
      (runOn (envU u) (prog k fac init us as v) fuel cs).halt = some h →
      ∃ fuel' cs', (runOn (envU u) (prog k' fac init us as v) fuel' cs').halt = some h ∧
        outOf (runOn (envU u) (prog k' fac init us as v) fuel' cs') =
          outOf (runOn (envU u) (prog k fac init us as v) fuel cs)

/-- Statement 4 with variant `v`: both directions. -/
def acTwinV (v : Nat) : Prop := acTwinDirV v 0 1 ∧ acTwinDirV v 1 0

def acSeqSpec : Prop := acSeqSpecV 0
def acExclusive : Prop := acExclusiveV 0
def acNoLostUpdate : Prop := acNoLostUpdateV 0
def acTwin : Prop := acTwinV 0

end CatsEffectInLean.Props.Phase7.AtomicCell
