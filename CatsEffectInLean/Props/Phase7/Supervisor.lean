import CatsEffectInLean.Std.Supervisor
import CatsEffectInLean.Model.SchedP
import CatsEffectInLean.Model.WellFormed

/-!
# `std.Supervisor`: properties (Phase 7, track V)

Mirror: `Std/Supervisor.lean`. `SV` = `std/shared/src/main/scala/cats/effect/std/Supervisor.scala`
at `v3.7.1`.

## Promise

Scaladoc (`SV:28-36`, `:95-103`, `:109-127`):

> A fiber-based supervisor that monitors the lifecycle of all fibers that are started via its
> interface. The lifecycles of all these spawned fibers are bound to the lifecycle of the
> [[Supervisor]] itself. ... The fibers started via the supervisor are guaranteed to be terminated
> when the supervisor is terminated. When a supervisor is finalized, all active and queued fibers
> will be safely finalized before finalization of the supervisor is complete.
>
> `supervise`: Starts the supplied effect `fa` on the supervisor. Trying to start an effect with
> this method on an already finalized supervisor results in an error (inside `F`).
>
> `apply(await)`: Creates a `Resource` scope within which fibers can be monitored. When this
> scope exits, all supervised fibers will be finalized. ... `await` the termination policy:
> true - wait for the completion of the active fibers; false - cancel the active fibers.

Read in context: when `use` returns, no supervised fiber still runs (`await = false`: canceled;
`await = true`: joined after a `Succeeded` body; after an `Errored` or `Canceled` body the code
cancels, `SV:169-172`); a `supervise` after the close raises and never runs `fa`; `fa` runs once
(no restart without `checkRestart`); a finished child leaves the state (no unbounded growth,
`SV:316-319`); no deadlock. The restart path (`checkRestart = Some(_ => true)`, Dispatcher's
`always`, `std/.../Dispatcher.scala:254`) must also stop at the close.

## Test program (harness)

Inputs: `aw` (await), `r` (`checkRestart = Some(_ => true)` or `None`), `cv` (state kind: 0 =
`applyForAsync`, the one `IO` takes; 1 = `applyForConcurrent`), user programs `ws` (one per child),
parents `ps` (child `j` is supervised by the root body if `ps[j] = 0`, by child `i` after its user
code if `ps[j] = i + 1` with `i < j`; otherwise never), and a user program `b` of the body.

1. Allocate the harness cells: `Ref` 0 = status list, 1 = user-code starts, 2 = finalizer runs,
   3 = "supervise raised `IllegalStateException`" flags (all lists of `k` zeros), 4 = the
   supervisor value (for the state observation). Keyed mode (`progK`, statement 2 only): also
   5 = user-code starts per `supervise` call, 6 = flags per call (lists, one entry per call;
   `tick` gives each call its number before `supervise`).
2. `Supervisor.use(s => body)`, then supervise the late children on the saved supervisor (the mirror `useIO`); `body` = save `s` in cell 4, supervise the
   children with parent 0 (each `supervise(child j).attempt`; an `IllegalStateException` sets
   flag `j`), then `b.attempt`, then `()`.
3. Child `j` = `IO.uncancelable(poll => enter(j) *> poll(ws[j].attempt).onCancel(fin(j)) *>
   mark(j, 2))` then supervise its own children. `enter` adds 1 to the starts and sets status 1;
   `fin` adds 1 to the finalizer runs and sets status 3.

The user programs get no handle (not the supervisor, not a harness cell, not a fiber); the
library of the statements is the `IO.never` closures (`supLib`): user code builds its own
programs and may wait forever; it cannot name a source of the harness (a harness source is a
closure reference that user code never holds). User programs
can raise, cancel themselves, wait forever, and start their own fibers. Schedules: every
`PChoice` list and fuel; the map order of `allFibers` is any permutation `ho`.

## Statements

1. `supNoLeak`: if the root is done, no child has status 1 (no child runs user code after the
   supervisor closed). Any `aw`, `r`, `cv`. Wrong functions: the finalizer drops its cancel/join
   (variant 7); the restart ignores `canceled` and `done` (variant 11).
2. `supClosedNoRun`: in every state, the child of a `supervise` call that raised
   `IllegalStateException` never started its user code (one key per call: keyed mode `progK`,
   review batch 23 C2); and when the root is done `Succeeded(())`, every late child
   (supervised after `use` returned) got `IllegalStateException`. Wrong function: `add` ignores
   the shutdown (variant 9). The first form (`supClosedNoRunIdxV`, key = child index) was false
   under restart for a harness reason.
3. `supRunsOnce`: without restart, in every state, each child started its user code at most
   once and its finalizer ran at most once. Wrong function: `supervise` doubles (variant 4).
4. `supAwaitJoins` (decision 63 companion): `aw = true`, no restart, flat (`ps` all 0), all user
   programs `IO.pure(())`: a done root is `Succeeded(())` and every child has status 2. Wrong
   functions: `supervise` raises or drops, the factory raises, `await = true` cancels.
5. `supNoDeadlock`: all user programs `IO.pure(())`, no restart, any `aw`, `cv`, `ps`: the run is
   never blocked. Wrong functions: `supervise` or the factory never returns.
6. `supRemoved`: without restart, in a blocked state, the supervisor map holds no fiber that
   has terminated. Wrong function: `remove` never removes (variant 10).

7. `supCancels`: `await = false`, children that sleep (`d ≥ 1`), a body `IO.pure(())` or
   `IO.cede`, no restart: when the root is done, no child finished its sleep. Wrong function: `await = false` joins (variant 8).

`supXV v` is statement X with mirror variant `v` (`supX = supXV 0`).
-/

namespace CatsEffectInLean.Props.Phase7.Supervisor

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Codec
open CatsEffectInLean.Std.Supervisor (SLam Sup)

/-- The namespace of the harness closures (track V: 80..89). -/
def hns : Nat := 82

/-- The harness lambdas. `s` is the supervisor value. -/
inductive HLam where
  /-- The thunk that allocates `Ref` 0-3 (`k` zeros each) and `Ref` 4. -/
  | newCells (k : Nat)
  /-- `_ => Supervisor.use(body)`. -/
  | afterCells (aw r : Bool) (cv v : Nat)
  /-- The `use` function `s => body`. -/
  | body
  /-- `_ => supervise the children of the root, then b.attempt`. -/
  | bKids (s : Val)
  /-- `_ => b.attempt.void`. -/
  | bUser
  /-- `_ => ()`. -/
  | unitK
  /-- The thunk that saves `s` in cell 4. -/
  | saveSup (s : Val)
  /-- The source of child `j` of supervisor `s` (a closure reference: user code never holds it). -/
  | src (s : Val) (j : Nat)
  /-- `{ case Left(e) => ...; case Right(_) => ... }` after `supervise(child j).attempt`; `p` the
  parent (0 = root), then the next children from `j + 1`. -/
  | rej (s : Val) (p j : Nat)
  /-- `poll => enter(j) *> ...` of child `j`. -/
  | cBody (j : Nat)
  /-- `_ => poll(ws[j].attempt).onCancel(fin(j)) *> mark(j, 2)`. -/
  | cRun (j m pp : Nat)
  /-- `_ => mark(j, 2)`. -/
  | cDone (j : Nat)
  /-- `_ => supervise the children of child j`. -/
  | cKids (s : Val) (j : Nat)
  /-- Thunk: starts of `j` + 1, status 1. -/
  | enter (j : Nat)
  /-- Thunk: finalizer runs of `j` + 1, status 3. -/
  | fin (j : Nat)
  /-- Thunk: status of `j` := `x`. -/
  | mark (j x : Nat)
  /-- Thunk: flag of `j` := 1. -/
  | flag (j : Nat)
  /-- `_ => true` (`checkRestart = Some(_ => true)`). -/
  | always
  /-- `_ => the next children of parent p from j + 1`. -/
  | next (s : Val) (p j : Nat)
  /-- `_ => cell 4` (the supervisor value), after `use` returned. -/
  | getSup
  /-- `s => supervise the late children (parent `late`)`. -/
  | lateK
  /-- The thunk that reads cell 4. -/
  | readSup
  -- Keyed mode (review batch 23, C2): one key per `supervise` call. The constructors below
  -- are used only by `progK`; `prog` (all other statements) never builds them, so its closure
  -- values are unchanged.
  /-- Keyed `newCells`: also `Ref` 5 (starts per call) and `Ref` 6 (flags per call), empty lists. -/
  | newCellsK (k : Nat)
  /-- Keyed `afterCells`. -/
  | afterCellsK (aw r : Bool) (cv v : Nat)
  /-- Keyed `use` function. -/
  | bodyK
  /-- Keyed `bKids`. -/
  | bKidsK (s : Val)
  /-- Keyed `lateK`. -/
  | lateKK
  /-- Thunk: the call number `n` = length of `Ref` 5; append a `0` to `Ref` 5 and `Ref` 6. -/
  | tick
  /-- `n => supervise(child j).attempt` with source `srcK s j n`, then `rejK s p j n`. -/
  | callK (s : Val) (p j : Nat)
  /-- The source of child `j`, call `n`. A restart reruns this source: same key. -/
  | srcK (s : Val) (j n : Nat)
  /-- Keyed `rej`. -/
  | rejK (s : Val) (p j n : Nat)
  /-- Keyed `next`. -/
  | nextK (s : Val) (p j : Nat)
  /-- `poll => enterK(j, n) *> ...` of child `j`, call `n`. -/
  | cBodyK (j n : Nat)
  /-- Keyed `cKids`. -/
  | cKidsK (s : Val) (j : Nat)
  /-- Thunk: `enter j`, and starts of call `n` + 1 (`Ref` 5). -/
  | enterK (j n : Nat)
  /-- Thunk: `flag j`, and flag of call `n` := 1 (`Ref` 6). -/
  | flagK (j n : Nat)
  deriving DecidableEq, Repr

def HLam.toVal : HLam → Val
  | .newCells k => cloVal hns 0 [.nat k]
  | .afterCells aw r cv v => cloVal hns 1 [.bool aw, .bool r, .nat cv, .nat v]
  | .body => cloVal hns 2 []
  | .bKids s => cloVal hns 3 [s]
  | .bUser => cloVal hns 4 []
  | .unitK => cloVal hns 5 []
  | .saveSup s => cloVal hns 6 [s]
  | .src s j => cloVal hns 7 [s, .nat j]
  | .rej s p j => cloVal hns 8 [s, .nat p, .nat j]
  | .cBody j => cloVal hns 9 [.nat j]
  | .cRun j m pp => cloVal hns 10 [.nat j, .poll m pp]
  | .cDone j => cloVal hns 11 [.nat j]
  | .cKids s j => cloVal hns 12 [s, .nat j]
  | .enter j => cloVal hns 13 [.nat j]
  | .fin j => cloVal hns 14 [.nat j]
  | .mark j x => cloVal hns 15 [.nat j, .nat x]
  | .flag j => cloVal hns 16 [.nat j]
  | .always => cloVal hns 17 []
  | .next s p j => cloVal hns 18 [s, .nat p, .nat j]
  | .getSup => cloVal hns 19 []
  | .lateK => cloVal hns 20 []
  | .readSup => cloVal hns 21 []
  | .newCellsK k => cloVal hns 22 [.nat k]
  | .afterCellsK aw r cv v => cloVal hns 23 [.bool aw, .bool r, .nat cv, .nat v]
  | .bodyK => cloVal hns 24 []
  | .bKidsK s => cloVal hns 25 [s]
  | .lateKK => cloVal hns 26 []
  | .tick => cloVal hns 27 []
  | .callK s p j => cloVal hns 28 [s, .nat p, .nat j]
  | .srcK s j n => cloVal hns 29 [s, .nat j, .nat n]
  | .rejK s p j n => cloVal hns 30 [s, .nat p, .nat j, .nat n]
  | .nextK s p j => cloVal hns 31 [s, .nat p, .nat j]
  | .cBodyK j n => cloVal hns 32 [.nat j, .nat n]
  | .cKidsK s j => cloVal hns 33 [s, .nat j]
  | .enterK j n => cloVal hns 34 [.nat j, .nat n]
  | .flagK j n => cloVal hns 35 [.nat j, .nat n]

def HLam.ofFields : Nat → List Val → Option HLam
  | 0, [.nat k] => some (.newCells k)
  | 1, [.bool aw, .bool r, .nat cv, .nat v] => some (.afterCells aw r cv v)
  | 2, [] => some .body
  | 3, [s] => some (.bKids s)
  | 4, [] => some .bUser
  | 5, [] => some .unitK
  | 6, [s] => some (.saveSup s)
  | 7, [s, .nat j] => some (.src s j)
  | 8, [s, .nat p, .nat j] => some (.rej s p j)
  | 9, [.nat j] => some (.cBody j)
  | 10, [.nat j, .poll m pp] => some (.cRun j m pp)
  | 11, [.nat j] => some (.cDone j)
  | 12, [s, .nat j] => some (.cKids s j)
  | 13, [.nat j] => some (.enter j)
  | 14, [.nat j] => some (.fin j)
  | 15, [.nat j, .nat x] => some (.mark j x)
  | 16, [.nat j] => some (.flag j)
  | 17, [] => some .always
  | 18, [s, .nat p, .nat j] => some (.next s p j)
  | 19, [] => some .getSup
  | 20, [] => some .lateK
  | 21, [] => some .readSup
  | 22, [.nat k] => some (.newCellsK k)
  | 23, [.bool aw, .bool r, .nat cv, .nat v] => some (.afterCellsK aw r cv v)
  | 24, [] => some .bodyK
  | 25, [s] => some (.bKidsK s)
  | 26, [] => some .lateKK
  | 27, [] => some .tick
  | 28, [s, .nat p, .nat j] => some (.callK s p j)
  | 29, [s, .nat j, .nat n] => some (.srcK s j n)
  | 30, [s, .nat p, .nat j, .nat n] => some (.rejK s p j n)
  | 31, [s, .nat p, .nat j] => some (.nextK s p j)
  | 32, [.nat j, .nat n] => some (.cBodyK j n)
  | 33, [s, .nat j] => some (.cKidsK s j)
  | 34, [.nat j, .nat n] => some (.enterK j n)
  | 35, [.nat j, .nat n] => some (.flagK j n)
  | _, _ => none

/-- The closure id (odd: library side, not public). -/
def HLam.id (l : HLam) : Nat := 2 * valToNat l.toVal + 1

def HLam.fn (l : HLam) : Fn := .user l.id

def HLam.ofId? (id : Nat) : Option HLam :=
  if isLibId id then
    match (cloOfId id).bind ofCloVal with
    | some (k, tag, fs) => if k == hns then HLam.ofFields tag fs else none
    | none => none
  else none

/-! ## Harness programs -/

/-- The list in a value (`[]` for another shape). -/
def lst (x : Val) : List Val := (unlistV x).getD []

/-- A number in list cell `c` at index `j` (`0` for another shape). -/
def natIn (refs : List Val) (c j : Nat) : Nat :=
  match (lst (refs.getD c .unit))[j]? with
  | some (.nat x) => x
  | _ => 0

/-- Set index `j` of list cell `c` to `x`. -/
def setIn (refs : List Val) (c j x : Nat) : UserEffect :=
  .writeRef c (listV ((lst (refs.getD c .unit)).set j (.nat x)))

/-- The parent number of a late child: supervised by the root after `use` returned. -/
def late : Nat := 1000000

/-- Child `j`: `IO.uncancelable(cBody j)`, then its own children. -/
def childIO (s : Val) (j : Nat) : IO := .flatMap (.uncancelable (HLam.cBody j).fn) (HLam.cKids s j).fn

/-- `supervise(child j)` on `s` (the mirror), with source `src s j`. -/
def superviseOf (s : Val) (j : Nat) : IO :=
  match CatsEffectInLean.Std.Supervisor.supOf? s with
  | some sp => CatsEffectInLean.Std.Supervisor.superviseIO sp (.fn (HLam.src s j).id)
  | none => .error CatsEffectInLean.Std.Supervisor.illErr

/-- Supervise the children `j' ≥ j` whose parent is `p` (`ps[j'] = p`; a child parent must be
an earlier child), each `supervise(child).attempt`, then `()`. -/
def kidsIO (ps : List Nat) (s : Val) (p : Nat) : (fuel j : Nat) → IO
  | 0, _ => .pure .unit
  | fuel + 1, j =>
    if j < ps.length then
      if ps.getD j 0 == p && (p == 0 || p == late || p ≤ j) then
        .flatMap (.attempt (superviseOf s j)) (HLam.rej s p j).fn
      else kidsIO ps s p fuel (j + 1)
    else .pure .unit

/-- The children of parent `p` from index `j`. -/
def kidsFrom (ps : List Nat) (s : Val) (p j : Nat) : IO := kidsIO ps s p ps.length j

/-! ### Keyed mode (review batch 23, C2)

Each `supervise(child j)` call first takes a fresh call number `n` (`tick`, one atomic user
call); the source of the call is `srcK s j n`. `enterK j n` counts the starts of call `n`
(`Ref` 5), `flagK j n` marks call `n` as rejected (`Ref` 6). Both also update the per-index cells
0-3 as `enter j` and `flag j` do. A restart reruns the same source, so its starts count under the
same key `n`; a rerun of a parent's `fa` makes new calls with new keys. -/

/-- Child `j`, call `n` (keyed): `IO.uncancelable(cBodyK j n)`, then its own children. -/
def childIOK (s : Val) (j n : Nat) : IO :=
  .flatMap (.uncancelable (HLam.cBodyK j n).fn) (HLam.cKidsK s j).fn

/-- `supervise(child j)` on `s`, call `n` (keyed), with source `srcK s j n`. -/
def superviseOfK (s : Val) (j n : Nat) : IO :=
  match CatsEffectInLean.Std.Supervisor.supOf? s with
  | some sp => CatsEffectInLean.Std.Supervisor.superviseIO sp (.fn (HLam.srcK s j n).id)
  | none => .error CatsEffectInLean.Std.Supervisor.illErr

/-- `kidsIO`, keyed: the same children in the same order; each call takes a key first. -/
def kidsIOK (ps : List Nat) (s : Val) (p : Nat) : (fuel j : Nat) → IO
  | 0, _ => .pure .unit
  | fuel + 1, j =>
    if j < ps.length then
      if ps.getD j 0 == p && (p == 0 || p == late || p ≤ j) then
        .flatMap (.delay HLam.tick.fn) (HLam.callK s p j).fn
      else kidsIOK ps s p fuel (j + 1)
    else .pure .unit

/-- The children of parent `p` from index `j` (keyed). -/
def kidsFromK (ps : List Nat) (s : Val) (p j : Nat) : IO := kidsIOK ps s p ps.length j

/-- Run a harness closure. -/
def HLam.call (ws : List IO) (ps : List Nat) (b : IO) (h : HLam) (arg : Val) (w : View) : UserResult :=
  let bad : UserResult := { out := .throw CatsEffectInLean.Std.Supervisor.illErr }
  match h, arg with
  | .newCells k', _ =>
    let z := listV (List.replicate k' (.nat 0))
    { effects := [.allocRef z, .allocRef z, .allocRef z, .allocRef z, .allocRef .unit], out := .ret .unit }
  | .afterCells aw r cv v, _ =>
    let rs : Val := if r then .some (.fn HLam.always.id) else .none
    { out := .prog (.flatMap (.flatMap (CatsEffectInLean.Std.Supervisor.useIO aw rs cv v HLam.body.id)
        HLam.getSup.fn) HLam.lateK.fn) }
  | .getSup, _ => { out := .prog (.delay HLam.readSup.fn) }
  | .readSup, _ => { out := .ret (w.refs.getD 4 .unit) }
  | .lateK, s => { out := .prog (kidsFrom ps s late 0) }
  | .body, s => { out := .prog (.flatMap (.delay (HLam.saveSup s).fn) (HLam.bKids s).fn) }
  | .bKids s, _ => { out := .prog (.flatMap (kidsFrom ps s 0 0) HLam.bUser.fn) }
  | .bUser, _ => { out := .prog (.map (.attempt b) HLam.unitK.fn) }
  | .unitK, _ => { out := .ret .unit }
  | .saveSup s, _ => { effects := [.writeRef 4 s], out := .ret .unit }
  | .src _ _, _ => bad
  | .rej s p j, x =>
    match x with
    | .left (.err e) =>
      if e == CatsEffectInLean.Std.Supervisor.iseErr then
        { out := .prog (.flatMap (.delay (HLam.flag j).fn) (HLam.next s p j).fn) }
      else { out := .prog (kidsFrom ps s p (j + 1)) }
    | _ => { out := .prog (kidsFrom ps s p (j + 1)) }
  | .next s p j, _ => { out := .prog (kidsFrom ps s p (j + 1)) }
  | .cBody j, .poll m pp => { out := .prog (.flatMap (.delay (HLam.enter j).fn) (HLam.cRun j m pp).fn) }
  | .cRun j m pp, _ =>
    { out := .prog (.flatMap (.onCancel (IO.applyPoll (.attempt (ws.getD j (.pure .unit))) m pp)
        (.delay (HLam.fin j).fn)) (HLam.cDone j).fn) }
  | .cDone j, _ => { out := .prog (.delay (HLam.mark j 2).fn) }
  | .cKids s j, _ => { out := .prog (kidsFrom ps s (j + 1) 0) }
  | .enter j, _ =>
    { effects := [setIn w.refs 1 j (natIn w.refs 1 j + 1), setIn w.refs 0 j 1], out := .ret .unit }
  | .fin j, _ =>
    { effects := [setIn w.refs 2 j (natIn w.refs 2 j + 1), setIn w.refs 0 j 3], out := .ret .unit }
  | .mark j x, _ => { effects := [setIn w.refs 0 j x], out := .ret .unit }
  | .flag j, _ => { effects := [setIn w.refs 3 j 1], out := .ret .unit }
  | .always, _ => { out := .ret (.bool true) }
  -- keyed mode
  | .newCellsK k', _ =>
    let z := listV (List.replicate k' (.nat 0))
    { effects := [.allocRef z, .allocRef z, .allocRef z, .allocRef z, .allocRef .unit,
        .allocRef (listV []), .allocRef (listV [])], out := .ret .unit }
  | .afterCellsK aw r cv v, _ =>
    let rs : Val := if r then .some (.fn HLam.always.id) else .none
    { out := .prog (.flatMap (.flatMap (CatsEffectInLean.Std.Supervisor.useIO aw rs cv v HLam.bodyK.id)
        HLam.getSup.fn) HLam.lateKK.fn) }
  | .lateKK, s => { out := .prog (kidsFromK ps s late 0) }
  | .bodyK, s => { out := .prog (.flatMap (.delay (HLam.saveSup s).fn) (HLam.bKidsK s).fn) }
  | .bKidsK s, _ => { out := .prog (.flatMap (kidsFromK ps s 0 0) HLam.bUser.fn) }
  | .tick, _ =>
    let n := (lst (w.refs.getD 5 .unit)).length
    { effects := [.writeRef 5 (listV (lst (w.refs.getD 5 .unit) ++ [.nat 0])),
        .writeRef 6 (listV (lst (w.refs.getD 6 .unit) ++ [.nat 0]))], out := .ret (.nat n) }
  | .callK s p j, .nat n =>
    { out := .prog (.flatMap (.attempt (superviseOfK s j n)) (HLam.rejK s p j n).fn) }
  | .srcK _ _ _, _ => bad
  | .rejK s p j n, x =>
    match x with
    | .left (.err e) =>
      if e == CatsEffectInLean.Std.Supervisor.iseErr then
        { out := .prog (.flatMap (.delay (HLam.flagK j n).fn) (HLam.nextK s p j).fn) }
      else { out := .prog (kidsFromK ps s p (j + 1)) }
    | _ => { out := .prog (kidsFromK ps s p (j + 1)) }
  | .nextK s p j, _ => { out := .prog (kidsFromK ps s p (j + 1)) }
  | .cBodyK j n, .poll m pp =>
    { out := .prog (.flatMap (.delay (HLam.enterK j n).fn) (HLam.cRun j m pp).fn) }
  | .cKidsK s j, _ => { out := .prog (kidsFromK ps s (j + 1) 0) }
  | .enterK j n, _ =>
    { effects := [setIn w.refs 1 j (natIn w.refs 1 j + 1), setIn w.refs 0 j 1,
        setIn w.refs 5 n (natIn w.refs 5 n + 1)], out := .ret .unit }
  | .flagK j n, _ => { effects := [setIn w.refs 3 j 1, setIn w.refs 6 n 1], out := .ret .unit }
  | _, _ => bad

/-- The test program (`v = 0`: Cats Effect v3.7.1). -/
def prog (aw r : Bool) (cv : Nat) (k : Nat) (v : Nat := 0) : IO :=
  .flatMap (.delay (HLam.newCells k).fn) (HLam.afterCells aw r cv v).fn

/-- The test program in keyed mode (statement 2): the same program as `prog`, plus a key per
`supervise` call. -/
def progK (aw r : Bool) (cv : Nat) (k : Nat) (v : Nat := 0) : IO :=
  .flatMap (.delay (HLam.newCellsK k).fn) (HLam.afterCellsK aw r cv v).fn

/-! ## Environment and run -/

/-- The external sources of the mirror: a harness source `src s j` is child `j`; nothing else
names a program. -/
def ioOf : Val → IO
  | .fn id =>
    match HLam.ofId? id with
    | some (.src s j) => childIO s j
    | some (.srcK s j n) => childIOK s j n
    | _ => .error CatsEffectInLean.Std.Supervisor.illErr
  | _ => .error CatsEffectInLean.Std.Supervisor.illErr

/-- Harness closures, then user code `u`. -/
def harnessed (ws : List IO) (ps : List Nat) (b : IO) (u : UserEnv) : UserEnv where
  call id arg refs := match HLam.ofId? id with
    | some h => h.call ws ps b arg { refs }
    | none => u.call id arg refs
  callV id arg w := match HLam.ofId? id with
    | some h => h.call ws ps b arg w
    | none => u.callV id arg w

/-- The user environment of the statements: the mirror (with `Bracket`, `Race`, `Timeout`), the
harness, user code `u`; map order `ho`. -/
def env (ho : List Val → List Val) (ws : List IO) (ps : List Nat) (b : IO) (u : UserEnv) : UserEnv :=
  CatsEffectInLean.Std.Supervisor.env ho ioOf (harnessed ws ps b u)

/-- The final state: `fuel` micro-steps of the preemptive scheduler with choices `cs`. -/
def run (ho : List Val → List Val) (aw r : Bool) (cv : Nat) (ws : List IO) (ps : List Nat) (b : IO)
    (u : UserEnv) (fuel : Nat) (cs : List PChoice) (v : Nat := 0) : Sched CounterMask :=
  runSchedStateP {} counterMaskModel (env ho ws ps b u) fuel cs
    (Sched.init counterMaskModel (prog aw r cv ws.length v))

/-- The final state of the keyed program `progK` (statement 2). -/
def runK (ho : List Val → List Val) (aw r : Bool) (cv : Nat) (ws : List IO) (ps : List Nat) (b : IO)
    (u : UserEnv) (fuel : Nat) (cs : List PChoice) (v : Nat := 0) : Sched CounterMask :=
  runSchedStateP {} counterMaskModel (env ho ws ps b u) fuel cs
    (Sched.init counterMaskModel (progK aw r cv ws.length v))

/-! ## Observations (harness cells, and the supervisor state for `supRemoved`) -/

/-- The status of child `j` (`Ref` 0). -/
def status {M : Type} (s : Sched M) (j : Nat) : Nat := natIn s.liveHeap.refs 0 j
/-- The user-code starts of child `j` (`Ref` 1). -/
def runs {M : Type} (s : Sched M) (j : Nat) : Nat := natIn s.liveHeap.refs 1 j
/-- The finalizer runs of child `j` (`Ref` 2). -/
def fins {M : Type} (s : Sched M) (j : Nat) : Nat := natIn s.liveHeap.refs 2 j
/-- Did `supervise(child j)` raise `IllegalStateException` (`Ref` 3)? -/
def rejected {M : Type} (s : Sched M) (j : Nat) : Nat := natIn s.liveHeap.refs 3 j

/-- Keyed mode: the user-code starts of the child of `supervise` call `n` (`Ref` 5), restarts
included. -/
def runsC {M : Type} (s : Sched M) (n : Nat) : Nat := natIn s.liveHeap.refs 5 n
/-- Keyed mode: did `supervise` call `n` raise `IllegalStateException` (`Ref` 6)? -/
def rejectedC {M : Type} (s : Sched M) (n : Nat) : Nat := natIn s.liveHeap.refs 6 n

/-- The fibers in the supervisor map (empty if no supervisor yet, or `null`). -/
def mapFibers {M : Type} (s : Sched M) : List Val :=
  match CatsEffectInLean.Std.Supervisor.supOf? (s.liveHeap.refs.getD 4 .unit) with
  | some sp =>
    match CatsEffectInLean.Std.Supervisor.mapOf? (s.liveHeap.refs.getD sp.m .unit) with
    | some (_, es) => es.map CatsEffectInLean.Std.Supervisor.entryFiber
    | none => []
  | none => []

/-- Has fiber value `x` terminated? -/
def terminated {M : Type} (s : Sched M) (x : Val) : Bool :=
  match x with
  | .fiber t => ((s.liveFibers.map (·.outcome))[t]?).any Option.isSome
  | _ => false

/-- Is `id` one of the `IO.never` closures (`Timeout.neverIO`, `IO.scala:1418-1431`)? They
capture only `Cont` and poll handles. -/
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

/-- The library of the statements: the `IO.never` closures only. User programs build their own
programs and may wait forever; they do not use a `Supervisor` of their own (no mirror closure is
public here; nested supervision is the harness tree `ps`). A harness source is a closure
reference, so no library closure can name it unless it is held (`WF.avail`). -/
@[reducible] def supLib : Lib := Lib.idFree isNeverClo

/-- The user programs are well-formed (decision 27), for every map order. -/
def AllWF (ho : List Val → List Val) (ws : List IO) (ps : List Nat) (b : IO) (u : UserEnv) : Prop :=
  ∀ p ∈ b :: ws, WellFormed supLib [] (env ho ws ps b u) p

/-- `ho` is a map order: a permutation of the entries. -/
def IsOrder (ho : List Val → List Val) : Prop := ∀ es, (ho es).Perm es

/-! ## Statements (with a mirror variant `v`; `v = 0` is Cats Effect v3.7.1) -/

/-- Statement 1 (variant `v`). -/
def supNoLeakV (v : Nat) : Prop :=
  ∀ (u : UserEnv) (ho : List Val → List Val) (aw r : Bool) (cv : Nat) (ws : List IO) (ps : List Nat)
    (b : IO), IsOrder ho → cv ≤ 1 → AllWF ho ws ps b u →
    ∀ (fuel : Nat) (cs : List PChoice) (oc : Outcome),
      (run ho aw r cv ws ps b u fuel cs v).halt = some (.done oc) →
      ∀ j, status (run ho aw r cv ws ps b u fuel cs v) j ≠ 1

/-- Statement 2, first form (Phase 7, track V), **superseded** by `supClosedNoRunV` (review batch
23, C2). Part 1 identifies a call by the child index `j`. Under restart (`r = true`) a parent's
`fa` runs again and calls `supervise(child j)` a second time; the first call can start child `j`
and the second call can raise after the close. The per-index cells then count two different calls,
so this form is false in the model for a reason in the harness, not in Cats Effect (`supsmoke
6000 11000000 v0`: 13 runs; `raw/project-decisions/2026-12-14-phase8-track-r-notes.md`). Not
registered; kept for the record. -/
def supClosedNoRunIdxV (v : Nat) : Prop :=
  ∀ (u : UserEnv) (ho : List Val → List Val) (aw r : Bool) (cv : Nat) (ws : List IO) (ps : List Nat)
    (b : IO), IsOrder ho → cv ≤ 1 → AllWF ho ws ps b u →
    ∀ (fuel : Nat) (cs : List PChoice) (j : Nat),
      (rejected (run ho aw r cv ws ps b u fuel cs v) j = 1 →
        runs (run ho aw r cv ws ps b u fuel cs v) j = 0) ∧
      ((run ho aw r cv ws ps b u fuel cs v).halt = some (.done (.succeeded .unit)) →
        ps.getD j 0 = late → j < ws.length →
        rejected (run ho aw r cv ws ps b u fuel cs v) j = 1)

/-- Statement 2 (variant `v`), keyed form (review batch 23, C2). The run is `runK`: the same
program with one key per `supervise` call. Part 1: if `supervise` call `n` raised
`IllegalStateException`, the child of call `n` never started its user code (restarts of call `n`
included). Part 2 is the part 2 of the first form (per child index `j`; a late child has one
call). Both values of `r`, every schedule, every map order. -/
def supClosedNoRunV (v : Nat) : Prop :=
  ∀ (u : UserEnv) (ho : List Val → List Val) (aw r : Bool) (cv : Nat) (ws : List IO) (ps : List Nat)
    (b : IO), IsOrder ho → cv ≤ 1 → AllWF ho ws ps b u →
    ∀ (fuel : Nat) (cs : List PChoice) (n j : Nat),
      (rejectedC (runK ho aw r cv ws ps b u fuel cs v) n = 1 →
        runsC (runK ho aw r cv ws ps b u fuel cs v) n = 0) ∧
      ((runK ho aw r cv ws ps b u fuel cs v).halt = some (.done (.succeeded .unit)) →
        ps.getD j 0 = late → j < ws.length →
        rejected (runK ho aw r cv ws ps b u fuel cs v) j = 1)

/-- Statement 3 (variant `v`). -/
def supRunsOnceV (v : Nat) : Prop :=
  ∀ (u : UserEnv) (ho : List Val → List Val) (aw : Bool) (cv : Nat) (ws : List IO) (ps : List Nat)
    (b : IO), IsOrder ho → cv ≤ 1 → AllWF ho ws ps b u →
    ∀ (fuel : Nat) (cs : List PChoice) (j : Nat),
      runs (run ho aw false cv ws ps b u fuel cs v) j ≤ 1 ∧
      fins (run ho aw false cv ws ps b u fuel cs v) j ≤ 1

/-- Statement 4 (variant `v`). -/
def supAwaitJoinsV (v : Nat) : Prop :=
  ∀ (u : UserEnv) (ho : List Val → List Val) (cv k : Nat),
    IsOrder ho → cv ≤ 1 →
    AllWF ho (List.replicate k (.pure .unit)) (List.replicate k 0) (.pure .unit) u →
    ∀ (fuel : Nat) (cs : List PChoice) (oc : Outcome),
      (run ho true false cv (List.replicate k (.pure .unit)) (List.replicate k 0) (.pure .unit) u fuel cs v).halt
        = some (.done oc) →
      oc = .succeeded .unit ∧
      ∀ j < k, status (run ho true false cv (List.replicate k (.pure .unit)) (List.replicate k 0) (.pure .unit)
        u fuel cs v) j = 2

/-- Statement 5 (variant `v`). -/
def supNoDeadlockV (v : Nat) : Prop :=
  ∀ (u : UserEnv) (ho : List Val → List Val) (aw : Bool) (cv k : Nat) (ps : List Nat),
    IsOrder ho → cv ≤ 1 →
    AllWF ho (List.replicate k (.pure .unit)) ps (.pure .unit) u →
    ∀ (fuel : Nat) (cs : List PChoice),
      (run ho aw false cv (List.replicate k (.pure .unit)) ps (.pure .unit) u fuel cs v).halt ≠ some .blocked

/-- Statement 6 (variant `v`). -/
def supRemovedV (v : Nat) : Prop :=
  ∀ (u : UserEnv) (ho : List Val → List Val) (aw : Bool) (cv : Nat) (ws : List IO) (ps : List Nat)
    (b : IO), IsOrder ho → cv ≤ 1 → AllWF ho ws ps b u →
    ∀ (fuel : Nat) (cs : List PChoice),
      (run ho aw false cv ws ps b u fuel cs v).halt = some .blocked →
      ∀ x ∈ mapFibers (run ho aw false cv ws ps b u fuel cs v),
        terminated (run ho aw false cv ws ps b u fuel cs v) x = false

/-- Statement 7 (variant `v`): `await = false` cancels. Children whose user program is a
`sleep(d)` with `d ≥ 1`, a body `b` that does not advance the clock (`IO.pure(())` or
`IO.cede`), no restart: when the root is done, no child finished its sleep (status 2): the close
canceled each child that was still sleeping. -/
def supCancelsV (v : Nat) : Prop :=
  ∀ (u : UserEnv) (ho : List Val → List Val) (cv : Nat) (ds : List Nat) (ps : List Nat) (b : IO),
    IsOrder ho → cv ≤ 1 → (∀ d ∈ ds, 1 ≤ d) → (b = .pure .unit ∨ b = .cede) →
    AllWF ho (ds.map Model.IO.sleep) ps b u →
    ∀ (fuel : Nat) (cs : List PChoice) (oc : Outcome),
      (run ho false false cv (ds.map Model.IO.sleep) ps b u fuel cs v).halt = some (.done oc) →
      ∀ j, status (run ho false false cv (ds.map Model.IO.sleep) ps b u fuel cs v) j ≠ 2

def supNoLeak : Prop := supNoLeakV 0
def supClosedNoRun : Prop := supClosedNoRunV 0
def supRunsOnce : Prop := supRunsOnceV 0
def supAwaitJoins : Prop := supAwaitJoinsV 0
def supNoDeadlock : Prop := supNoDeadlockV 0
def supRemoved : Prop := supRemovedV 0
def supCancels : Prop := supCancelsV 0

end CatsEffectInLean.Props.Phase7.Supervisor
