import CatsEffectInLean.Props.Phase7.Dispatcher

/-!
# `std.Dispatcher`: the result `Future` of a canceled effect (Phase 8 batch 8.12, track N7)

Mirror: `Std/Dispatcher.lean` (track P7D). `DP` = `std/shared/src/main/scala/cats/effect/std/Dispatcher.scala`
at `v3.7.1`. Harness: statement 8 of `Props/Phase7/Dispatcher.lean` (`cancelInp`): the `use` body
submits tasks with `unsafeToFutureCancelable`, waits until each task started, calls its cancel
action and waits until the cancel's `Future` completed.

## Promise

`DP:62-66`: `unsafeToFutureCancelable` "Submits an effect to be executed, returning a `Future`
that holds the result of its evaluation, along with a cancelation token that can be used to cancel
the original effect." The twin `IO#unsafeToFutureCancelable` (`core/shared/src/main/scala/cats/effect/IO.scala:1092-1102`)
fails its `Future` with `CancellationException("The fiber was canceled")` when the fiber is
canceled. An undisputed invariant: a caller that awaits the `Future` of a canceled effect does
not hang.

## Code (v3.7.1)

The `promisory` (`DP:300-321`) completes `result` only in `redeemWith` (`DP:317-319`), after
`poll(fe.guarantee(completeState))`. A cancel of a `Running` effect cancels the fiber of the
`promisory` inside `poll` (`DP:351-356`, `:425-430`, `:618-619`): `redeemWith` never runs and
`result` stays empty. A cancel of an `Unstarted` effect (`DP:343-349`) makes the worker skip the
effect (`DP:453-454`): `result` stays empty too.

## Statement

`dispCanceledFutureFailsV v`: `parallel`, tasks that sleep (`d ≥ 1`) from the body, `sw`: when the
root is done, the result `Future` of every task is completed with a failure (the IO twin's
`CancellationException`; any failure is accepted). Refuted for `v = 0` (CE-0147).
-/

namespace CatsEffectInLean.Props.Phase8.DispatcherFuture

open CatsEffectInLean.Model
open CatsEffectInLean.Props.Phase7.Dispatcher

/-- Is the result `Future` of task `j` completed with a failure? Cell 6 holds the submission
result `pair (ref result) cancel` (`Std/Dispatcher.lean`, `DL.submit`); a promise cell is
`pair forget r` with `r = some x` when completed (`promV`). -/
def futFailed {M : Type} (s : Sched M) (j : Nat) : Bool :=
  match (lst (s.liveHeap.refs.getD 6 .unit))[j]? with
  | some (.pair (.ref p) _) =>
    match s.liveHeap.refs.getD p .unit with
    | .pair _ (.some (.left (.err _))) => true
    | _ => false
  | _ => false

/-- The statement with mirror variant `v` (`v = 0`: Cats Effect v3.7.1; `v = 33`: fixed twin). -/
def dispCanceledFutureFailsV (v : Nat) : Prop :=
  ∀ (u : UserEnv) (ho : List Val → List Val) (aw : Bool) (n : Nat) (wc : Val) (ds : List Nat),
    (∀ d ∈ ds, 1 ≤ d) → Hyp ho n (cancelInp ds) u →
    ∀ (fuel : Nat) (cs : List PChoice) (oc : Outcome),
      (run ho true aw n wc (cancelInp ds) u fuel cs v).halt = some (.done oc) →
      ∀ j < ds.length, futFailed (run ho true aw n wc (cancelInp ds) u fuel cs v) j = true

/-- The registered statement (Cats Effect v3.7.1). -/
def dispCanceledFutureFails : Prop := dispCanceledFutureFailsV 0

end CatsEffectInLean.Props.Phase8.DispatcherFuture
