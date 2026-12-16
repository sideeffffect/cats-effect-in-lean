package cats.effect.difftest

// Program language, format v1 (v0 is a subset). Spec: wiki/methodology/difftest-program-format.md

/** An error value. `User(code)` is the error that the program raises. `Foreign` is any
  * other Throwable (a harness or CE internal error); a generated program must not produce it.
  */
enum Err:
  case User(code: Long)
  case Foreign(desc: String)

/** The untyped value domain. Handles (fiber, ref, deferred) are only made at run time. */
enum Val:
  case VUnit
  case VBool(b: Boolean)
  case VNat(n: Long)
  case VPair(a: Val, b: Val)
  case VLeft(v: Val)
  case VRight(v: Val)
  case VSucceeded(v: Val)
  case VErrored(e: Err)
  case VCanceled
  case VFiber(id: Int)
  case VRef(id: Int)
  case VDeferred(id: Int)
  case VQueue(id: Int) // v1
  case VMemo(id: Int) // v2 (track M): the `get` of a `memoize`
  case VSem(id: Int) // v2 (Phase 7, track S): a `Semaphore[IO]`
  case VMutex(id: Int) // v2 (Phase 7, track S): a `Mutex[IO]`
  case VLatch(id: Int) // v2 (Phase 7, track L): a `CountDownLatch`
  case VBarrier(id: Int) // v2 (Phase 7, track L): a `CyclicBarrier`
  case VSup(id: Int) // v2 (Phase 7, track V): a `Supervisor[IO]`
  case VDisp(id: Int) // v2 (Phase 7, track P7D): a `Dispatcher[IO]`
  case VFut(id: Int) // v2 (Phase 7, track P7D): a `Future` (and the cancel action, if any) of a submission
  case VCell(id: Int) // v2 (Phase 7, track A): an `AtomicCell[IO, Val]`
  case VHs(id: Int) // v2 (Phase 7, track H): a `NonEmptyHotswap` or `Hotswap`
  case VDq(id: Int) // v2 (Phase 7, track D): a `Dequeue[IO, Val]`
  case VPq(id: Int) // v2 (Phase 7, track D): a `PQueue[IO, Val]`
  case VMapRef(id: Int) // v2 (Phase 7, track M): a `MapRef[IO, Int, Option[Val]]`
  case VSetter(id: Int) // v2 (Phase 7, track M): the setter of an `access`
  case VLocal(id: Int) // v2 (Phase 8, track N4): an `IOLocal[Val]`

/** An argument position: a literal value or a bound variable. */
enum Atom:
  case Lit(v: Val)
  case Var(x: String)

enum When:
  case Sync, Later

/** One call of an `async` callback. `res` is Right(value) or Left(error code). */
final case class CbCall(when: When, res: Either[Long, Val])

enum Prog:
  case Pure(a: Atom)
  case Raise(code: Long)
  case Delay(fn: Int, arg: Atom)
  case Bind(x: String, e: Prog, k: Prog)
  case Seq(ps: List[Prog])
  case Map(e: Prog, fn: Int)
  case HandleErrorWith(e: Prog, x: String, k: Prog)
  case Attempt(e: Prog)
  case Uncancelable(p: String, body: Prog)
  case Poll(p: String, e: Prog)
  case OnCancel(e: Prog, fin: Prog, tag: Long)
  case GuaranteeCase(e: Prog, x: String, fin: Prog, tag: Long)
  case Canceled
  case Cede
  case Start(e: Prog)
  case Join(f: Atom)
  case Cancel(f: Atom)
  case RacePair(a: Prog, b: Prog)
  case Sleep(ms: Long)
  case RefNew(a: Atom)
  case RefGet(r: Atom)
  case RefSet(r: Atom, a: Atom)
  case RefModify(r: Atom, fn: Int)
  case DeferredNew
  case DeferredGet(d: Atom)
  case DeferredComplete(d: Atom, a: Atom)
  case Async(cbs: List[CbCall], fin: Option[Prog], tag: Long)
  case Never
  case Case(on: Atom, l: String, lk: Prog, r: String, rk: Prog)
  case Split(on: Atom, a: String, b: String, k: Prog)
  // ---- format v1
  /** Root only: `e.syncStep(limit).unsafeRunSync()` before the run, then the selected `IO`. */
  case SyncStep(e: Prog, limit: Int)
  case Timeout(e: Prog, ms: Long)
  case TimeoutTo(e: Prog, ms: Long, fb: Prog)
  case QueueNew
  case QueueOffer(q: Atom, a: Atom)
  case QueueTake(q: Atom)
  case QueueTryTake(q: Atom)
  case AllocatedCase(r: Res)
  // ---- format v2 (track R: race, both, raceOutcome, bothOutcome)
  case Race(a: Prog, b: Prog)
  case RaceOutcome(a: Prog, b: Prog)
  case Both(a: Prog, b: Prog)
  case BothOutcome(a: Prog, b: Prog)
  // ---- format v2 (Phase 6, track G)
  /** `e.guarantee(IO.delay(emit fin) *> fin.void)`. */
  case Guarantee(e: Prog, fin: Prog, tag: Long)
  /** `acq.bracket(x => use)(x => IO.delay(emit fin) *> rel.void)`. */
  case Bracket(acq: Prog, x: String, use: Prog, rel: Prog, tag: Long)
  /** `acq.bracketCase(x => use)((x, oc) => ocVal(oc).flatMap(y => IO.delay(emit fin) *> rel.void))`. */
  case BracketCase(acq: Prog, x: String, use: Prog, y: String, rel: Prog, tag: Long)
  /** `IO.bracketFull(poll => acq)(x => use)((x, oc) => ...)` (release as in `BracketCase`). */
  case BracketFull(poll: String, acq: Prog, x: String, use: Prog, y: String, rel: Prog, tag: Long)
  // ---- format v2 (Phase 6, track M)
  /** `e.memoize.map(get => VMemo(h.newMemo(get)))`. */
  case Memoize(e: Prog)
  /** The `get` of a memo handle (the `IO[Val]` itself). */
  case MemoGet(m: Atom)
  // ---- format v2 (Phase 6, track Res)
  /** `I_R(r).use(x => k)`. */
  case RUse(r: Res, x: String, k: Prog)
  /** `I_R(r).allocated.flatMap { case (x, rel) => k.flatMap(b => rel.as(b)) }`. */
  case RAllocated(r: Res, x: String, k: Prog)
  // ---- format v2 (Phase 6, batch 6.3)
  /** `IO.parTraverseN(n)(xs)(x => f).map(list)`; the list result is right-nested pairs ending in unit. */
  case ParTraverseN(n: Int, xs: List[Atom], x: String, f: Prog)
  // ---- format v2 (Phase 7, track Q): the `Queue` factories of both families and their ops
  /** `Queue.<kind>[IO, Val](cap).map(q => VQueue(h.newQueue(q)))` (see `Interp.newQueueOf`). */
  case QNew(kind: String, cap: Int)
  /** `queueOf(q).offer(v).as(VUnit)`. */
  case QOffer(q: Atom, a: Atom)
  /** `queueOf(q).tryOffer(v).map(VBool(_))`. */
  case QTryOffer(q: Atom, a: Atom)
  /** `queueOf(q).take`. */
  case QTake(q: Atom)
  /** `queueOf(q).tryTake.map { case Some(v) => VRight(v); case None => VLeft(VUnit) }`. */
  case QTryTake(q: Atom)
  /** `queueOf(q).size.map(n => VNat(n))`. */
  case QSize(q: Atom)
  /** `queueOf(q).tryTakeN(if (n == 0) None else Some(n))` as a pair list (review batch 20, C6). */
  case QTryTakeN(q: Atom, n: Int)
  // ---- format v2 (Phase 7, track S): `std.Semaphore`, `std.Mutex`
  /** `Semaphore[IO](n).map(s => VSem(h.newSem(s)))`. */
  case SemNew(n: Long)
  /** `semOf(s).acquireN(n).as(VUnit)`. */
  case SemAcquireN(s: Atom, n: Long)
  /** `semOf(s).releaseN(n).as(VUnit)`. */
  case SemReleaseN(s: Atom, n: Long)
  /** `semOf(s).tryAcquireN(n).map(VBool(_))`. */
  case SemTryAcquireN(s: Atom, n: Long)
  /** `semOf(s).available.map(VNat(_))`. */
  case SemAvailable(s: Atom)
  /** `semOf(s).count.map(c => if (c >= 0) VRight(VNat(c)) else VLeft(VNat(-c)))`. */
  case SemCount(s: Atom)
  /** `semOf(s).permit.use(_ => e)`. */
  case SemPermit(s: Atom, e: Prog)
  /** `Mutex[IO].map(m => VMutex(h.newMutex(m)))`. */
  case MutexNew
  /** `mutexOf(m).lock.use(_ => e)`. */
  case MutexLock(m: Atom, e: Prog)
  // ---- format v2 (Phase 7, track L)
  /** `CountDownLatch[IO](n).map(l => VLatch(h.newLatch(l)))`. */
  case CdlNew(n: Int)
  /** `latchOf(l).release.as(VUnit)`. */
  case CdlRelease(l: Atom)
  /** `latchOf(l).await.as(VUnit)`. */
  case CdlAwait(l: Atom)
  /** `CyclicBarrier[IO](n).map(b => VBarrier(h.newBarrier(b)))`. */
  case CbNew(n: Int)
  /** `barrierOf(b).await.as(VUnit)`. */
  case CbAwait(b: Atom)
  // ---- format v2 (Phase 7, track V)
  /** `SupervisorShim(aw, rs, cv).use(s => k[x := VSup(h.newSup(s))])`. */
  case SupUse(aw: Boolean, rs: Boolean, cv: Boolean, x: String, k: Prog)
  /** `supOf(s).supervise(e).map(f => VFiber(h.fiberHandle(f)))`. */
  case Supervise(s: Atom, e: Prog)
  // ---- format v2 (Phase 7, track P7D)
  /** `(if par Dispatcher.parallel[IO](aw) else Dispatcher.sequential[IO](aw)).use(d => k[x := VDisp(h.newDisp(d))])`. */
  case DUse(par: Boolean, aw: Boolean, x: String, k: Prog)
  /** `{ val fa = I(e); IO(dispOf(d).unsafeToFutureCancelable(fa)).map(p => VFut(h.newFut(p))) }`. */
  case DSubmit(d: Atom, e: Prog)
  /** `{ val fa = I(e); IO(dispOf(d).unsafeRunAndForget(fa)).as(VUnit) }`. */
  case DForget(d: Atom, e: Prog)
  /** `IO(futOf(f)._2()).map(c => VFut(h.newFut((c, null))))`. */
  case DCancel(f: Atom)
  /** `IO(futOf(f)._1.value).map(pollVal)`. */
  case DPoll(f: Atom)
  // ---- format v2 (Phase 7, track A): `std.AtomicCell`
  /** `k = 0`: `AtomicCell[IO].of(v)` (`AsyncImpl`); `k = 1`: `AtomicCell.concurrent[IO, Val](v)`
    * (`ConcurrentImpl`); then `.map(c => VCell(h.newCell(c)))`. */
  case AcOf(k: Int, v: Atom)
  /** `AtomicCell[IO].empty[Val](using ValZero, IO.asyncForIO).map(c => VCell(h.newCell(c)))`. */
  case AcEmpty
  /** `cellOf(c).get`. */
  case AcGet(c: Atom)
  /** `op` = `acSet` (`cellOf(c).set(v).as(VUnit)`) or `acGetAndSet` (`cellOf(c).getAndSet(v)`). */
  case AcVal(op: String, c: Atom, v: Atom)
  /** `cellOf(c).<op>(s => call(fn, s))` (`modify`: the result must be a pair; `update`: `.as(VUnit)`). */
  case AcFn(op: String, c: Atom, fn: Int)
  /** `cellOf(c).<op>(s => I(e)[x := s])` (`evalModify`: `.map` to a pair; `evalUpdate`: `.as(VUnit)`). */
  case AcEval(op: String, c: Atom, x: String, e: Prog)
  // ---- format v2 (Phase 7, track H)
  /** `kind` 0 `NonEmptyHotswap(res)`, 1 `NonEmptyHotswap.empty`, 2 `Hotswap.create`, 3 `Hotswap(res)`; then `.use(h => k[x := ...])`. */
  case HsUse(kind: Int, res: Option[Res], x: String, k: Prog)
  /** `hsOf(h).swap(res)` (kind 1: `res.map(Some(_))`); `.as(VUnit)` except for `Hotswap` (returns `R`). */
  case HsSwap(h: Atom, res: Res)
  /** `hsOf(h).get.use(y => e)` (kind 1: `getOpt`; the `Option` kinds bind `optVal`). */
  case HsGet(h: Atom, y: String, e: Prog)
  /** `hsOf(h).clear.as(VUnit)` (kinds 1, 2). */
  case HsClear(h: Atom)
  // ---- format v2 (Phase 7, track D): `std.Dequeue`, `std.PQueue`
  /** `unb`: `Dequeue.unbounded[IO, Val]`, else `Dequeue.bounded[IO, Val](cap)`; then `VDq`. */
  case DqNew(cap: Int, unb: Boolean)
  /** Dequeue operation `i` (`Json.DqOps(i)`) on `dqOf(q)` with argument `v` (an element, a list, or
    * the `n` of `tryTake*N` (`0` = `None`); `VUnit` if none). See `Interp.dqOp`. */
  case DqOp(i: Int, q: Atom, v: Atom)
  /** `unb`: `PQueue.unbounded[IO, Val]`, else `PQueue.bounded[IO, Val](cap)` (`Order` of `VNat`); then `VPq`. */
  case PqNew(cap: Int, unb: Boolean)
  /** Priority queue operation `i` (`Json.PqOps(i)`) on `pqOf(q)` with argument `v`. See `Interp.pqOp`. */
  case PqOp(i: Int, q: Atom, v: Atom)
  // ---- format v2 (Phase 7, track M): `std.MapRef`. Every op ends with one `.map(conv)`.
  /** Factory `k` (0 `ofConcurrentHashMap`, 1 `inConcurrentHashMap`, 2 `MapRef.apply`, 3
    * `ofScalaConcurrentTrieMap`, 4 `inScalaConcurrentTrieMap`, 5 `ofSingleImmutableMap(Map.from(init))`,
    * 6 `inSingleImmutableMap(...)`, 7 `ofShardedImmutableMap(n)`, 8 `inShardedImmutableMap(n)`), then
    * `.map(m => VMapRef(h.newMapRef(m)))`. */
  case MrNew(k: Int, n: Int, init: List[(Long, Atom)])
  /** `mrGet`, `mrSet`, `mrGetAndSet`, `mrUnsetKey`, `mrSetKeyValue`, `mrGetAndSetKeyValue`
    * on `mapRefOf(m)(keyOf(k))` (`d`: `.withDefaultValue(d)` first). */
  case MrVal(op: String, m: Atom, k: Atom, d: Option[Atom], v: Option[Atom])
  /** The function ops (`mrUpdate`, `mrModify`, ...): the user function `fn`, wrapped. */
  case MrFn(op: String, m: Atom, k: Atom, d: Option[Atom], fn: Int)
  /** `IO.pure(x).flatMap(setterOf(s)).map(VBool(_))`. */
  case MrSetter(s: Atom, v: Atom)
  /** `ref.access.flatMap { case (o, set) => run(e, env + (x -> optVal(o)) + (s -> VSetter(...))) }`. */
  case MrAccess(m: Atom, k: Atom, d: Option[Atom], x: String, s: String, e: Prog)

  // ---- format v2 (Phase 8, batch 8.9, track N4): `IOLocal`
  /** `IOLocal(v).map(l => VLocal(h.newLocal(l)))`. */
  case LocalNew(v: Atom)
  /** `IOLocal` operation `i` (`Json.LocalOps(i)`) on `localOf(l)`: `get`, `set(v).as(VUnit)`,
    * `reset.as(VUnit)`, `update(s => call(fn, s)).as(VUnit)`, `modify(s => asPair(call(fn, s)))`,
    * `getAndSet(v)`, `getAndReset`. `v` is the value (`set`, `getAndSet`), `fn` the user function
    * (`update`, `modify`); unused fields are `VUnit` / `0`. A throw of `fn` is recorded in
    * `Harness.escaped` (it leaves the run loop, `IOFiber.scala:1058-1063`). */
  case LocalOp(i: Int, l: Atom, v: Atom, fn: Int)

/** A `Resource[IO, Val]` (format v1). It occurs only under `AllocatedCase`. */
enum Res:
  case RPure(a: Atom)
  case REval(e: Prog)
  case RMake(acq: Prog, x: String, rel: Prog)
  case RFlatMap(r: Res, x: String, k: Res)
  /** `I_R(a).both(I_R(b)).map { case (x, y) => VPair(x, y) }` (format v2, track Res). */
  case RBoth(a: Res, b: Res)
  /** `throw UserError(c)` when the term is built (format v2, Phase 8 track N5). Only as the `k` of
    * an `RFlatMap`: the `flatMap` function throws (CE-0145). */
  case RThrow(c: Long)
  /** `I_R(res).guaranteeCase { case Outcome.Succeeded(_) => I_R(succ).map(_ => ()); case _ =>
    * I_R(other).map(_ => ()) }`
    * (format v2, Phase 8 track N6, CE-0146). `succ` and `other` are built when `fin` is called;
    * `RThrow` is allowed at their top. */
  case RGuaranteeCase(r: Res, succ: Res, other: Res)

/** One entry of a replay choice list. */
enum Choice:
  case Pick(i: Int)
  case CancelFiber(handle: Int)

enum Mode:
  case Replay(choices: List[Choice])
  case TestControlSeed(seed: Long)

/** `runtime`: the `IORuntimeConfig` thresholds (cancelation check, auto-yield) of a replay run;
  * `None` is the default config.
  */
final case class TestCase(
    id: String,
    mode: Mode,
    prog: Prog,
    maxSteps: Int,
    version: Int = Json.FormatVersion,
    runtime: Option[(Int, Int)] = None)

final class DecodeError(msg: String) extends Exception(msg)
