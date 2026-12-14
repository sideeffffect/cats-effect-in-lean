import CatsEffectInLean.Proofs.Phase7.MapRefDefs

/-!
# `MapRef`: satisfiability witnesses, wrong-function tests, battery table (Phase 7, track M)

Decision 53: for each statement of `Props/Phase7/MapRef.lean`, one input meets every hypothesis and
reaches the interesting case of the conclusion (kernel-checked, `decide +kernel`; lean_lib
`HeavyProofs`, decision 69). Review rubric (wrong-function test): a wrong variant of the mirror
breaks the statement on a well-formed input.

| Statement | Witness (interesting case) | Wrong function |
|---|---|---|
| `mrSeqSpec` | `seq_sat_f` for every factory `f = 0..8`: a 33-operation script with all 17 operations, plain and `withDefaultValue`, raising and unsetting functions, `access` with and without a change of the same key: done `Succeeded(())`, the specified 40 answers | battery below (86 variants) |
| `mrAccessKeyIndep` | refuted: `MapRefAccess.mrAccessKeyIndep_refuted` (`ofSingleImmutableMap`); `chm_meets` (`ofConcurrentHashMap` meets it) | — |
| `mrNoLostUpdate` | `nlu_sat_chm`, `nlu_sat_single`: five fibers (`update`, `modify`, `tryUpdate`, a raising `updateAndGet`, `modifyState`), a preempting schedule, all joined: done `Succeeded(Some(fin))` within the bounds | `nlu_split_chm`, `nlu_split_single`: variant 150 (read and write in two steps), two `update` fibers, a preempting schedule: an update is lost |

## Decision 63 battery (`Proofs/Phase7/MapRefBattery{A,B}.lean`)

Every variant breaks `mrSeqSpec` on a script `[set key 0 to 5; the operation; get key 0]`
(`ofConcurrentHashMap`), fuel 300, FIFO schedule:

| Operation | raises | hangs | drops | doubles |
|---|---|---|---|---|
| `get` | `get_raises` | `get_hangs` | `get_drops` (answer `()`) | meaningless: no effect |
| `set` | `set_raises` | `set_hangs` | `set_drops` | meaningless: `set(a)` twice is `set(a)` |
| `getAndSet` | `getAndSet_raises` | `getAndSet_hangs` | `getAndSet_drops` | `getAndSet_doubles` (answer `Some 7`) |
| `update` | `update_raises` | `update_hangs` | `update_drops` | `update_doubles` |
| `modify` | `modify_raises` | `modify_hangs` | `modify_drops` | `modify_doubles` |
| `tryUpdate` | `tryUpdate_raises` | `tryUpdate_hangs` | `tryUpdate_drops` | `tryUpdate_doubles` |
| `tryModify` | `tryModify_raises` | `tryModify_hangs` | `tryModify_drops` | `tryModify_doubles` |
| `access` | `access_raises` | `access_hangs` | `access_drops` | meaningless: a second snapshot, no write |
| `getAndUpdate` | `getAndUpdate_raises` | `getAndUpdate_hangs` | `getAndUpdate_drops` | `getAndUpdate_doubles` |
| `updateAndGet` | `updateAndGet_raises` | `updateAndGet_hangs` | `updateAndGet_drops` | `updateAndGet_doubles` |
| `modifyState` | `modifyState_raises` | `modifyState_hangs` | `modifyState_drops` | `modifyState_doubles` |
| `tryModifyState` | `tryModifyState_raises` | `tryModifyState_hangs` | `tryModifyState_drops` | `tryModifyState_doubles` |
| `unsetKey` | `unsetKey_raises` | `unsetKey_hangs` | `unsetKey_drops` | meaningless: idempotent |
| `setKeyValue` | `setKeyValue_raises` | `setKeyValue_hangs` | `setKeyValue_drops` | meaningless: idempotent |
| `getAndSetKeyValue` | `getAndSetKeyValue_raises` | `getAndSetKeyValue_hangs` | `getAndSetKeyValue_drops` | `getAndSetKeyValue_doubles` |
| `updateKeyValueIfSet` | `updateKeyValueIfSet_raises` | `updateKeyValueIfSet_hangs` | `updateKeyValueIfSet_drops` | `updateKeyValueIfSet_doubles` |
| `modifyKeyValueIfSet` | `modifyKeyValueIfSet_raises` | `modifyKeyValueIfSet_hangs` | `modifyKeyValueIfSet_drops` | `modifyKeyValueIfSet_doubles` |
| each factory `f` (9) | `<factory>_raises` (root `Errored`) | `<factory>_hangs` | meaningless: only the allocation | meaningless |

Also: `setter_ignores_snapshot` (`ofConcurrentHashMap`), `setter_ignores_snapshot_single` (variant 151:
the setter writes after the key changed); `oneSided_get_drops_*` (`get` drops on kinds ≠ 0 only:
`TrieMap`, single map, sharded map; `mrSeqSpec` quantifies over all factories, so it also states the
twins). Variant 150 is the wrong function of `mrNoLostUpdate` (above).

`v0_*` (Cats Effect v3.7.1, variant 0, meets the specification on every battery input): checked by
evaluation (`seqGood`) when the battery was written; `seq_sat_*` here are the kernel-checked
witnesses.
-/

namespace CatsEffectInLean.Proofs.Phase7.MapRefWitness

open CatsEffectInLean.Model
open CatsEffectInLean.Props.Phase7.MapRef
open CatsEffectInLean.Proofs.Phase7.MapRefDefs

def f (b : BH) : Val := b.fn
def S (n : Nat) : Val := .some (.nat n)

/-- All 17 operations, plain and `withDefaultValue`; raising and unsetting functions; `access` with
and without a change of the same key. -/
def script : List SOp := [
  ⟨0, 1, .unit, .unit⟩, ⟨1, 0, .unit, S 3⟩, ⟨2, 0, .unit, S 4⟩, ⟨3, 0, .unit, f (.add 1)⟩,
  ⟨4, 0, .unit, f (.modAdd 2)⟩, ⟨5, 2, .unit, f (.add 1)⟩, ⟨6, 2, .unit, f (.modAdd 1)⟩,
  ⟨7, 1, .unit, .pair (S 6) .none⟩, ⟨7, 1, .unit, .pair (S 7) (.some (.pair (.nat 1) (S 9)))⟩,
  ⟨8, 3, .unit, f (.add 1)⟩, ⟨9, 3, .unit, f (.add 1)⟩, ⟨10, 3, .unit, f (.modAdd 1)⟩,
  ⟨11, 3, .unit, f (.modAdd 1)⟩, ⟨12, 3, .unit, .unit⟩, ⟨13, 3, .unit, .nat 8⟩, ⟨14, 3, .unit, .nat 9⟩,
  ⟨15, 3, .unit, f (.add 1)⟩, ⟨16, 3, .unit, f (.modAdd 1)⟩, ⟨15, 5, .unit, f (.add 1)⟩,
  ⟨16, 5, .unit, f (.modAdd 1)⟩, ⟨3, 0, .unit, f .raise⟩, ⟨4, 0, .unit, f .raise⟩, ⟨3, 0, .unit, f .del⟩,
  ⟨0, 1, S 0, .unit⟩, ⟨1, 1, S 0, .nat 4⟩, ⟨1, 1, S 0, .nat 0⟩, ⟨3, 2, S 3, f (.add 2)⟩,
  ⟨4, 2, S 3, f (.modAdd 1)⟩, ⟨7, 3, S 0, .pair (.nat 0) .none⟩, ⟨7, 3, S 0, .pair (.nat 5) .none⟩,
  ⟨7, 3, S 0, .pair (.nat 1) (.some (.pair (.nat 3) (.nat 2)))⟩, ⟨0, 3, .unit, .unit⟩, ⟨0, 0, .unit, .unit⟩]

theorem script_noCross : ∀ o ∈ script, o.cross = false := by decide

set_option maxRecDepth 100000 in
theorem seq_sat_0 : seqGood 0 0 2 [(1, 2)] script 400 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem seq_sat_1 : seqGood 0 1 2 [(1, 2)] script 400 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem seq_sat_2 : seqGood 0 2 2 [(1, 2)] script 400 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem seq_sat_3 : seqGood 0 3 2 [(1, 2)] script 400 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem seq_sat_4 : seqGood 0 4 2 [(1, 2)] script 400 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem seq_sat_5 : seqGood 0 5 2 [(1, 2)] script 400 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem seq_sat_6 : seqGood 0 6 2 [(1, 2)] script 400 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem seq_sat_7 : seqGood 0 7 2 [(1, 2)] script 400 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem seq_sat_8 : seqGood 0 8 2 [(1, 2)] script 400 = true := by decide +kernel

/-! ## Statement 3 -/

/-- A pseudo-random schedule: `pick` and `preempt` choices from a linear congruential generator. -/
def lcg (s : Nat) : Nat := (s * 1103515245 + 12345) % 2147483648

/-- `len` choices; the newest seed first. A fold, not a recursive `def`: a heavy module must not
contain one (Lean adds a `partial` `choices._unsafe_rec`; `tools/ModuleAxioms.lean`). -/
def choices (s len : Nat) : List PChoice :=
  ((List.range len).foldl (fun (st : Nat × List PChoice) _ =>
    let s' := lcg st.1
    (s', (if s' % 5 == 0 then PChoice.preempt else PChoice.pick (s' / 7 % 4)) :: st.2)) (s, [])).2

/-- The run stops `Succeeded(Some(fin))` and the conclusion holds. -/
def nluSat (f n k a0 : Nat) (us : List IncUse) (as : List Act) (fuel : Nat) (cs : List PChoice) : Bool :=
  let s := runOn envN (nluProg f n k a0 us as) fuel cs
  (match s.halt with
   | some (.done (.succeeded (.some (.nat _)))) => true
   | _ => false) && nluOk a0 us as s

def us5 : List IncUse := [⟨3, false⟩, ⟨4, false⟩, ⟨5, false⟩, ⟨9, true⟩, ⟨10, false⟩]
def as5 : List Act := [.cede, .join 0, .join 1, .join 2, .join 3, .join 4]

theorem us5_ok : (∀ u ∈ us5, u.valid = true) ∧ AllEnded us5.length as5 := by
  refine ⟨by decide, ?_⟩
  intro j hj
  simp only [us5, List.length_cons, List.length_nil] at hj
  left
  simp only [as5, List.mem_cons, List.mem_nil_iff, reduceCtorEq, Act.join.injEq, or_false, false_or]
  omega

set_option maxRecDepth 100000 in
theorem nlu_sat_chm : nluSat 0 2 0 3 us5 as5 600 (choices 59 60) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nlu_sat_single : nluSat 5 2 0 3 us5 as5 600 (choices 59 60) = true := by decide +kernel

def us2 : List IncUse := [⟨3, false⟩, ⟨3, false⟩]
def as2 : List Act := [.join 0, .join 1]

theorem us2_ok : (∀ u ∈ us2, u.valid = true) ∧ AllEnded us2.length as2 := by
  refine ⟨by decide, ?_⟩
  intro j hj
  simp only [us2, List.length_cons, List.length_nil] at hj
  left
  simp only [as2, List.mem_cons, List.mem_nil_iff, Act.join.injEq, or_false]
  omega

set_option maxRecDepth 100000 in
/-- Variant 150 (`ConcurrentHashMap` `update` reads and writes in two steps): a lost update. -/
theorem nlu_split_chm : ¬ mrNoLostUpdateV 150 :=
  breaks_of_nluBad 150 0 2 0 3 us2 as2 600 (choices 59 60) (by decide) (by decide) us2_ok.1 us2_ok.2
    (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant 150 on `ofSingleImmutableMap` (`SyncRef` `update` in two steps): a lost update. -/
theorem nlu_split_single : ¬ mrNoLostUpdateV 150 :=
  breaks_of_nluBad 150 5 2 0 3 us2 as2 600 (choices 57 60) (by decide) (by decide) us2_ok.1 us2_ok.2
    (by decide +kernel)

end CatsEffectInLean.Proofs.Phase7.MapRefWitness
