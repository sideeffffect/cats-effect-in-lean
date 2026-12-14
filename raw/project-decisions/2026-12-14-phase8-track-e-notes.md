# Phase 8 batch 8.1, track E: notes (2026-12-14)

Own findings of track E (agent notes, source for wiki/methodology/phase8-search.md).

## Candidates

- (a) Escaped poll in a finalizer (decision 11): bug CE-0140. IOFiber.scala v3.7.1: Uncancelable
  id = masks + 1 (:562-563); prepareFiberForCancelation masks += 1 (:1145); UnmaskRunLoop matches
  masks == id (:593-594); shouldFinalize at the top of runLoop (:242-244) then calls
  prepareFiberForCancelation(null) again: it pops finalizers without running them and ends with
  done(Canceled) without the canceler callback. Reproducer: A, B (finalizers skipped), C (outside
  cancel pending after 10 s), D (control) on v3.7.1, series/3.x (3.7.1-89-de84c01) and
  series/3.7.x (3.7.1-15-2f94201). Lean: guaranteeFinalizerOnce_refuted,
  bracketReleaseOnce_refuted (Proofs/Phase8/PollInFinalizer.lean); fixed twin specMaskModel
  (PollInFinalizerFixed, TwinChecks; test/Phase8/PollInFinalizerTwin.lean). Model: 3 of 9
  observations violate the claim on counter masks, 0 on spec masks. Ordinary inputs: new open
  entries *.noPoll (user code never applies a poll).
- (b) Masked-end Succeeded (decisions 19/20): deliberate. IOSuite.scala:1307-1312 asserts
  Outcome.succeeded for uncancelable(_ => canceled.onCancel(unit)) in a fiber; :1192-1195 asserts
  self-cancel with a following flatMap. PureConc gives Canceled (masked canceled does
  tryPut(Canceled)). Model agrees with IO (test/Phase8/MaskedEndSucceeded.lean). Side note: with
  a following flatMap whose function throws, the model gives Errored (the function runs in the
  succeeded chain before the next run-loop iteration), as IOFiber does; not pursued.
- (c) racePair loser report (decisions 24/25): bug CE-0141. IOFiber.done reports an Errored
  outcome only when no callback received it (:1099-1103). start fibers have no callback; both
  racePair fibers keep the race callback (:934-935). Real library: start never joined ->
  reported List(boom); racePair loser never joined -> List(). Model: start side 1 of 3 outcomes
  reports, racePair side 0 of 6. Lean: racePairLoserReported_refuted (heavy, 158 s, 13.7 GB;
  first witness with cedes needed > 25 GB and was killed).

## Duplicate searches (gh search, read-only)

- CE-0140: 20 queries (poll finalizer, poll onCancel, finalizers skipped, cancel hangs, ...);
  related #681, #3474; no duplicate.
- (b): queries in issues/PRs for masked end Succeeded; no hits.
- CE-0141: racePair reportFailure, racePair loser error, racePair unhandled error, loser fiber
  error lost, reportUnhandledFiberErrors racePair, unjoined fiber error reported, reportFailure
  race, race loser exception, unhandled fiber errors, errors in fibers not joined; related #3151,
  #2962; no duplicate.

## Search runs (exit codes 0 unless noted)

- leaksmoke 4000 seeds 1001, 50001: 2 x 2,808,000 runs, 0 violations.
- ptsmoke 300 seed 1001: 186,432 stopped runs, 0; ptsmoke 150 seed 5001: 93,216, 0.
- qsmoke 600 30 101 (pre-merge binary): 90,000 stopped, 0; qsmoke 300 30 202 (merged): 45,000, 0.
- semsmoke 100 1001: 34,800 stopped, 0.
- latchsmoke 30000 0 v0 and 15000 1000000 v0: 0 violations, 0 hypothesis failures.
- supsmoke 6000 1000 v0: 0 (done 5191, blocked 335).
- dispsmoke 1000 1000 v0: open entries 0; CE-0090/CE-0091 again (468/449), twins 0.
- acsmoke 1000 1 v0: 0; acsmoke 200 7 (variants + acTwin): 0, acTwin 200/200.
- dqsmoke 3000 10 101: 67,360 stopped, 0 failures; dqsmoke 1500 10 202: 33,600, 0
  (CE-0120, CE-0121 counted).
- hssmoke 400 1000 v0: open entries 0; statement 4 = CE-0100 (29).
- memosmoke 40000 0 150 and 20000 1000000 400: 0 new; stuck only CE-0030 fa; twin never.
- bracketsmoke 200000 0 nopoll: 0 violations; wrong functions 1,727 breaks; poll mode finds
  CE-0140.
- lawsmoke 2000 0 3 and 800 100000 4: 0 differences for both laws.
- A T3 server restart killed the first queue; jobs were restarted with smaller bounds.

## Gotchas

- rw [h] at <global theorem> fails ("expected single reference to variable"): copy it first.
- A variable command cannot follow a doc comment.
- A Nat-literal match with recursion hit maxRecDepth in a compiled tool; if-chains work.
- pkill -f pattern matched the calling shell.
- check_heavy_module.sh fails ("changed the work tree") when files are edited during the build.
- difftest/py/selftest.py has a 60 s limit; it failed at 64 s on a loaded machine.
