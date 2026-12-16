# Phase 8 batch 8.9, track N4: `.pos` fatal part, D1 citation, IOLocal and CE-0144 (2026-12-15)

Source: own work of the track N4 agent on branch `feat/phase8-batch9-n4-resource-search` (base `9e3c034`), Cats Effect v3.7.1 source at `~/Projects/cats-effect` (read only), scala-cli runs, difftest runs, Lean kernel checks, read-only `gh` searches.

## Candidates and outcomes

| # | Candidate | Source | Outcome |
|---|---|---|---|
| C2 | Review 28: `.pos` met by an always-fatal `timeoutTo` | `IO.scala:833-835`, `:840` | third conjunct (`PlainInput → isFatalOrUncaught = false`); kernel wrong functions; still open |
| D1 | citation `Deferred.scala:33-41` | review 28 | fixed in Lean, registry, wiki |
| L1 | `IOLocal#update`/`modify`: an exception of the function | twin `Ref#update` (`SyncRef.scala:65-72`, `:86-95`); run-loop invariant (`IOFiber.scala:280-286`) | **CE-0144** refuted; reproduced on v3.7.1 and series/3.x |
| R1 | `Resource.race`: the winner is canceled when the loser self-cancels | `Resource.scala` race, `GenSpawn#race` | same as `GenSpawn#race` since 3.5 (laws deprecated); deliberate; not stated |
| R2 | `Resource.start` fiber-state protocol; `memoizedAcquire` | `Resource.scala` | read; no defect found |

Bug ids used: CE-0144 only. Codec namespace: 154 only (`Model/IOLocal.lean`; the fixed-twin closures `FK` of the proofs use the same namespace with tags 20-22, which `LL.ofFields` does not decode). Namespace 153 was already used by `Props/Phase8/DeferredOnce.lean` (batch 8.8).

## C2: `.pos` third conjunct

- `PlainInput env body`: `plainIO body` and every even-id user call has `plainOut` (no fatal throw, a returned program is plain). `plainIO`: no fatal `Error`, no `Local`, no library closure except `Timeout.TLam.neverBody` in an `IOCont`. Reason for the closure exclusion: the model calls a library closure with an ill-typed argument by the fatal marker `999999`; Scala types forbid it. `aborted` is a model stop; not in the claim.
- Kernel: `pos_satisfiable'` (extended), `pos_plain`, `fatalCall_breaks` (always throws fatal 78: summary `fatal`), `uncaughtCall_breaks` (a `Local` whose function throws code 0: summary `uncaught`); body `IO.pure(7)`, `d = 1`, FIFO, fuel 200.
- `tosmoke 200000 0`: 27,604 bodies; `d > 0` 150,058 runs, 0 token violations, 0 misses, 0 fatal/uncaught; wrong breaks 150,058 / 69,359 / 133,557 / 150,058 / 150,058 (error, no source, never, fatal, uncaught); wrong no-cancel 35,693. `tosmoke 100000 7000000`: 15,970 bodies; `d > 0` 75,065, 0 violations; wrong 75,065 / 34,589 / 66,778 / 75,065 / 75,065. Exit 0 both.
- Real library `SmokeOutcome.scala 1500 0 fatal` (TestControl): 1500 runs, 0 misses, 0 fatal or other exceptions; wrong error / no source / never break 1500 / 1500 / 1332; the always-fatal `timeoutTo` gives `other StackOverflowError` (a break).

## L1: IOLocal, CE-0144

- Found by comparing the `try` pattern over all run-loop cases: case 22 (`Local`, `IOFiber.scala:1058-1063`) calls `cur.f(localState)` with no `try`.
- Probe (`spikes/iolocal-throw/Probe.scala`): control `Left(Boom)`; `update` throws: hang, stack trace from `IOLocal.update` → `IOFiber.runLoop(1061)` → `WorkerThread.run`.
- Mirror `Model/IOLocal.lean`; difftest ops `local*`, outcome `uncaught` (Scala harness `noteEscape`, the replay stops after the step).
- Difftest: `opcount.py --seeds 161 162 163 --n 20000 --boost tpl_local=33`: 60,000 of 60,000 agree; `localNew`/`localGet` 52,391 (17,436 / 17,452 / 17,503), `localSet` 24,151, `localReset` 17,129, `localUpdate` 31,578, `localModify` 26,542, `localGetAndSet` 20,013, `localGetAndReset` 17,100; 0 unsupported. Time 6,792 s. Fixed cases `cases/iolocal.jsonl` (29; 15 replay agree, 14 testcontrol unsupported in Lean). selftest 51.1 s, ok. Scala tests 1452 passed.
- Lean: `updateErrorValue_refuted`, `modifyErrorValue_refuted` (d = 3, f throws UserError(5), FIFO, fuel 100: `uncaught`); fixed twin `fixedOp` (`get.map(f).flatMap(set)`): `Errored`; returning `f`: mirror and twin `Succeeded(())` / `Succeeded(8)`; wrong functions `wrong_err`, `wrong_skip`, `wrong_fatal`, `wrong_cancel` (each `¬ ErrorValueWith`).
- Gotcha: `simp only [IOLocal.objOf?, ll_ofId]` on the concrete id `(LL.obj r d).id` gave a kernel deterministic timeout (2.5 min); the same lemma for a variable id (`objOf_of`) checks at once.
- Reproducer `scripts/run_reproducers.sh CE-0144`: v3.7.1 and `3.7.1-89-de84c01` (series/3.x snapshot): (A)-(E) hung, finalizer not run, twins `Left(Boom)`, `REPRODUCED CE-0144`, exit 0. origin/series/3.x head `afba151302` has the same case 22.
- Duplicate searches (gh, typelevel/cats-effect): issues 'IOLocal update throws', 'IOLocal exception', 'IOLocal modify exception', 'IO.Local exception', 'IOLocal hang', 'IOLocal lens throw', 'IOLocal error': 0; PRs 'IOLocal update throws', 'IOLocal exception': 0; 'IOLocal' (11 issues): none relevant.

## Process notes

- The opcount ran (Lean `cediff`, about 130 MB) while small `lake build`s ran; free memory stayed above 40 GB.
- Model difference: an uncaught exception stops the whole model run; the real runtime drops only that fiber. The difftest runner stops at the first escape, so this is not compared.
