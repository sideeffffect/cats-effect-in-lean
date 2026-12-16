package cats.effect.difftest

import cats.effect.{Deferred, Fiber, IO, IOLocal, Outcome, Poll, Ref, Resource}
import cats.effect.std.{AtomicCell, CountDownLatch, MapRef, CyclicBarrier, Dispatcher, DispatcherShim, Mutex, Queue, Semaphore, Supervisor, SupervisorShim}
import cats.effect.std.{CountDownLatch, CyclicBarrier, Dispatcher, DispatcherShim, Mutex, NonEmptyHotswap, Queue, Semaphore, Supervisor, SupervisorShim}
import cats.effect.std.HotswapShim
import cats.effect.std.{Dequeue, PQueue}

import scala.concurrent.Future
import scala.util.{Failure, Success}

import scala.collection.mutable.ArrayBuffer
import scala.concurrent.duration.*
import scala.util.control.NonFatal

import java.util.concurrent.TimeoutException

import Val.*

/** A runnable with a fixed label for the schedule log (callback tasks, timer tasks). */
trait Labeled extends Runnable:
  def label: String

final class CbTask(val label: String, body: () => Unit) extends Labeled:
  def run(): Unit = body()

/** Run-time state of one test case: trace and handle tables. Handle ids count up from 0 in
  * creation order per kind. Fiber handle 0 is the root fiber (replay mode only).
  */
final class Harness:
  private val buf = ArrayBuffer.empty[ujson.Value]
  def emit(ev: ujson.Obj): Unit = synchronized { buf += ev; () }
  def trace: List[ujson.Value] = synchronized(buf.toList)

  val fibers = ArrayBuffer[Fiber[IO, Throwable, Val]](null) // slot 0: root
  private val fiberIds = new java.util.IdentityHashMap[AnyRef, Integer]
  val refs = ArrayBuffer.empty[Ref[IO, Val]]
  val deferreds = ArrayBuffer.empty[Deferred[IO, Val]]
  private var asyncs = 0

  def setRoot(f: Fiber[IO, Throwable, Val]): Unit = synchronized {
    fibers(0) = f; fiberIds.put(f, 0); ()
  }

  def fiberHandle(f: Fiber[IO, Throwable, Val]): Int = synchronized {
    val old = fiberIds.get(f)
    if old != null then old.intValue
    else
      fibers += f
      fiberIds.put(f, fibers.size - 1)
      fibers.size - 1
  }

  /** Fiber object of a handle, if it exists (used for external cancel). */
  def fiberAt(h: Int): Option[Fiber[IO, Throwable, Val]] = synchronized {
    if h >= 0 && h < fibers.size then Option(fibers(h)) else None
  }

  /** Handle of a fiber object, if it has one (used to label tasks). */
  def handleOf(r: AnyRef): Option[Int] = synchronized(Option(fiberIds.get(r)).map(_.intValue))

  def newRef(r: Ref[IO, Val]): Int = synchronized { refs += r; refs.size - 1 }
  def newDeferred(d: Deferred[IO, Val]): Int = synchronized { deferreds += d; deferreds.size - 1 }
  val queues = ArrayBuffer.empty[Queue[IO, Val]]
  def newQueue(q: Queue[IO, Val]): Int = synchronized { queues += q; queues.size - 1 }
  val memos = ArrayBuffer.empty[IO[Val]]
  def newMemo(g: IO[Val]): Int = synchronized { memos += g; memos.size - 1 }
  val sems = ArrayBuffer.empty[Semaphore[IO]]
  def newSem(s: Semaphore[IO]): Int = synchronized { sems += s; sems.size - 1 }
  val mutexes = ArrayBuffer.empty[Mutex[IO]]
  def newMutex(m: Mutex[IO]): Int = synchronized { mutexes += m; mutexes.size - 1 }
  val latches = ArrayBuffer.empty[CountDownLatch[IO]]
  def newLatch(l: CountDownLatch[IO]): Int = synchronized { latches += l; latches.size - 1 }
  val barriers = ArrayBuffer.empty[CyclicBarrier[IO]]
  def newBarrier(b: CyclicBarrier[IO]): Int = synchronized { barriers += b; barriers.size - 1 }
  val sups = ArrayBuffer.empty[Supervisor[IO]]
  def newSup(s: Supervisor[IO]): Int = synchronized { sups += s; sups.size - 1 }
  val disps = ArrayBuffer.empty[Dispatcher[IO]]
  def newDisp(d: Dispatcher[IO]): Int = synchronized { disps += d; disps.size - 1 }
  val futs = ArrayBuffer.empty[(Future[Val], () => Future[Unit])]
  def newFut(p: (Future[Val], () => Future[Unit])): Int = synchronized { futs += p; futs.size - 1 }
  /** Phase 8, track N4: the `IOLocal`s, and the first exception that a function of an `IOLocal`
    * operation threw (it leaves the run loop: the runner stops with outcome `uncaught`). */
  val locals = ArrayBuffer.empty[IOLocal[Val]]
  def newLocal(l: IOLocal[Val]): Int = synchronized { locals += l; locals.size - 1 }
  @volatile var escaped: Option[Throwable] = None
  def noteEscape(t: Throwable): Unit = synchronized { if escaped.isEmpty then escaped = Some(t) }
  val cells = ArrayBuffer.empty[AtomicCell[IO, Val]]
  def newCell(c: AtomicCell[IO, Val]): Int = synchronized { cells += c; cells.size - 1 }
  /** Phase 7, track H: the hotswaps, with their kind (`0` `NonEmptyHotswap[Val]`, `1` `NonEmptyHotswap[Option[Val]]`, `2` `Hotswap[Val]`). */
  val hss = ArrayBuffer.empty[(Int, AnyRef)]
  def newHs(kind: Int, hs: AnyRef): Int = synchronized { hss += ((kind, hs)); hss.size - 1 }
  /** Phase 7, track D: the dequeues and priority queues. */
  val dqs = ArrayBuffer.empty[Dequeue[IO, Val]]
  def newDq(q: Dequeue[IO, Val]): Int = synchronized { dqs += q; dqs.size - 1 }
  val pqs = ArrayBuffer.empty[PQueue[IO, Val]]
  def newPq(q: PQueue[IO, Val]): Int = synchronized { pqs += q; pqs.size - 1 }
  val maprefs = ArrayBuffer.empty[MapRef[IO, Int, Option[Val]]]
  def newMapRef(m: MapRef[IO, Int, Option[Val]]): Int = synchronized { maprefs += m; maprefs.size - 1 }
  /** A setter and whether it takes an `Option` (not the setter of a `withDefaultValue` ref). */
  val setters = ArrayBuffer.empty[(Boolean, Any => IO[Boolean])]
  def newSetter(opt: Boolean, s: Any => IO[Boolean]): Int = synchronized { setters += ((opt, s)); setters.size - 1 }
  def newAsync(): Int = synchronized { asyncs += 1; asyncs - 1 }

/** The error code of `java.util.concurrent.TimeoutException` (format v1). The value language has
  * no other way to see it. Lean: `Model.Timeout.timeoutCode` (10^6) minus the user-code offset 2.
  * Generated programs never raise this code.
  */
val TimeoutCode: Long = 999998L

/** The error code of a `Throwable` in the value language, if it has one. */
object CodeOf:
  def unapply(t: Throwable): Option[Long] = t match
    case UserError(c) => Some(c)
    case _: TimeoutException => Some(TimeoutCode)
    case _ => None

/** Interpreter: Prog => IO[Val]. Each case is one fixed IO term; the Lean model mirrors these
  * terms one to one (see the spec table in wiki/methodology/difftest-program-format.md).
  */
final class Interp(h: Harness):
  private enum Bound:
    case V(v: Val)
    case P(p: Poll[IO])

  private type Env = Map[String, Bound]

  def apply(p: Prog): IO[Val] = run(p, Map.empty)

  /** The root program. A root `syncStep` runs here, on the caller thread, before the runtime
    * runs anything: `e.syncStep(limit).unsafeRunSync()`, then `Left(io) => io`,
    * `Right(a) => IO.pure(a)` (AsyncLaws.scala:84-88); a throw gives `IO.raiseError(t)`.
    */
  def root(p: Prog): IO[Val] = p match
    case Prog.SyncStep(e, limit) =>
      try
        run(e, Map.empty).syncStep(limit).unsafeRunSync() match
          case Left(io) => io
          case Right(a) => IO.pure(a)
      catch case NonFatal(t) => IO.raiseError(t)
    case _ => apply(p)

  private def atom(a: Atom, env: Env): Val = a match
    case Atom.Lit(v) => v
    case Atom.Var(x) =>
      env.get(x) match
        case Some(Bound.V(v)) => v
        case _ => throw TypeError(s"'$x' is not a bound value") // the decoder prevents this

  private def ev(kind: String, fields: (String, ujson.Value)*): ujson.Obj =
    ujson.Obj.from(("ev" -> ujson.Str(kind)) +: fields)

  private def call(fn: Int, v: Val): Val =
    h.emit(ev("call", "fn" -> fn, "arg" -> Json.encodeVal(v)))
    UserFns(fn, v)

  private def errOf(t: Throwable): Err = t match
    case CodeOf(c) => Err.User(c)
    case other => Err.Foreign(s"${other.getClass.getSimpleName}: ${other.getMessage}")

  private def ocVal(oc: Outcome[IO, Throwable, Val]): IO[Val] = oc match
    case Outcome.Succeeded(fa) => fa.map(VSucceeded(_))
    case Outcome.Errored(t) => IO.pure(VErrored(errOf(t)))
    case Outcome.Canceled() => IO.pure(VCanceled)

  private def fiberOf(v: Val): Fiber[IO, Throwable, Val] = v match
    case VFiber(i) if h.fiberAt(i).isDefined => h.fiberAt(i).get
    case _ => throw TypeError(s"not a fiber handle: $v")

  private def refOf(v: Val): (Int, Ref[IO, Val]) = v match
    case VRef(i) => (i, h.refs(i))
    case _ => throw TypeError(s"not a ref handle: $v")

  private def queueOf(v: Val): Queue[IO, Val] = v match
    case VQueue(i) => h.queues(i)
    case _ => throw TypeError(s"not a queue handle: $v")

  private def memoOf(v: Val): IO[Val] = v match
    case VMemo(i) => h.memos(i)
    case _ => throw TypeError(s"not a memo handle: $v")

  private def semOf(v: Val): Semaphore[IO] = v match
    case VSem(i) => h.sems(i)
    case _ => throw TypeError(s"not a semaphore handle: $v")

  private def mutexOf(v: Val): Mutex[IO] = v match
    case VMutex(i) => h.mutexes(i)
    case _ => throw TypeError(s"not a mutex handle: $v")

  private def latchOf(v: Val): CountDownLatch[IO] = v match
    case VLatch(i) => h.latches(i)
    case _ => throw TypeError(s"not a latch handle: $v")

  private def barrierOf(v: Val): CyclicBarrier[IO] = v match
    case VBarrier(i) => h.barriers(i)
    case _ => throw TypeError(s"not a barrier handle: $v")

  private def supOf(v: Val): Supervisor[IO] = v match
    case VSup(i) => h.sups(i)
    case _ => throw TypeError(s"not a supervisor handle: $v")

  private def dispOf(v: Val): Dispatcher[IO] = v match
    case VDisp(i) => h.disps(i)
    case _ => throw TypeError(s"not a dispatcher handle: $v")

  private def localOf(v: Val): IOLocal[Val] = v match
    case VLocal(i) => h.locals(i)
    case _ => throw TypeError(s"not a local handle: $v")

  /** The function of an `IOLocal` operation: `call(fn, s)` (with `asPair` for `modify`). A throw
    * is noted in the harness (only an observation; it is rethrown unchanged). */
  private def localFn[B](g: => B): B =
    try g
    catch
      case t if NonFatal(t) => h.noteEscape(t); throw t

  private def cellOf(v: Val): AtomicCell[IO, Val] = v match
    case VCell(i) => h.cells(i)
    case _ => throw TypeError(s"not a cell handle: $v")

  /** The `Monoid[Val]` of `acEmpty` (format v2, track A): `empty = VNat(0)`; `combine` is never used. */
  private val valZero: cats.Monoid[Val] = new cats.Monoid[Val]:
    def empty: Val = VNat(0)
    def combine(x: Val, y: Val): Val = throw TypeError("valZero.combine")

  private def asPair(op: String, v: Val): (Val, Val) = v match
    case VPair(a, b) => (a, b)
    case other => throw TypeError(s"$op: the function must return a pair, got $other")

  private def dqOf(v: Val): Dequeue[IO, Val] = v match
    case VDq(i) => h.dqs(i)
    case _ => throw TypeError(s"not a dequeue handle: $v")

  private def pqOf(v: Val): PQueue[IO, Val] = v match
    case VPq(i) => h.pqs(i)
    case _ => throw TypeError(s"not a priority queue handle: $v")

  /** Track D: `Order[Val]` of the priority queues: numbers by value; other values are a `TypeError`
    * (the Lean side: `PQueue.natLe` is `false`; generated programs offer numbers only). */
  private val valOrder: cats.Order[Val] = cats.Order.from {
    case (VNat(a), VNat(b)) => java.lang.Long.compare(a, b)
    case (a, b) => throw TypeError(s"pq order: not numbers: $a, $b")
  }

  /** Track D: a Scala list of a list value (right-nested pairs that end in `VUnit`). */
  private def listOf(v: Val): List[Val] = v match
    case VUnit => Nil
    case VPair(a, b) => a :: listOf(b)
    case _ => throw TypeError(s"not a list: $v")

  /** Track D: the list value of a Scala list. */
  private def listVal(l: List[Val]): Val = l.foldRight(VUnit: Val)((a, b) => VPair(a, b))

  private def maxN(v: Val): Option[Int] = v match
    case VNat(0) => None
    case VNat(n) => Some(n.toInt)
    case _ => throw TypeError(s"not a number: $v")

  /** Track D: `Dequeue` operation `i` (`Json.DqOps`, `DOp.idx` of `Std/Dequeue.lean`). */
  private def dqOp(i: Int, q: Dequeue[IO, Val], v: Val): IO[Val] = i match
    case 0 => q.offerBack(v).as(VUnit)
    case 1 => q.offerFront(v).as(VUnit)
    case 2 => q.tryOfferBack(v).map(b => VBool(b))
    case 3 => q.tryOfferFront(v).map(b => VBool(b))
    case 4 => q.takeBack
    case 5 => q.takeFront
    case 6 => q.tryTakeBack.map(optVal)
    case 7 => q.tryTakeFront.map(optVal)
    case 8 => q.reverse.as(VUnit)
    case 9 => q.size.map(n => VNat(n.toLong))
    case 10 => q.tryOfferBackN(listOf(v)).map(listVal)
    case 11 => q.tryOfferFrontN(listOf(v)).map(listVal)
    case 12 => q.tryTakeBackN(maxN(v)).map(listVal)
    case _ => q.tryTakeFrontN(maxN(v)).map(listVal)

  /** Track D: `PQueue` operation `i` (`Json.PqOps`, `POp.idx` of `Std/PQueue.lean`). */
  private def pqOp(i: Int, q: PQueue[IO, Val], v: Val): IO[Val] = i match
    case 0 => q.offer(v).as(VUnit)
    case 1 => q.tryOffer(v).map(b => VBool(b))
    case 2 => q.take
    case 3 => q.tryTake.map(optVal)
    case 4 => q.size.map(n => VNat(n.toLong))
    case 5 => q.tryOfferN(listOf(v)).map(listVal)
    case _ => q.tryTakeN(maxN(v)).map(listVal)

  private def hsOf(v: Val): (Int, AnyRef) = v match
    case VHs(i) => h.hss(i)
    case _ => throw TypeError(s"not a hotswap handle: $v")

  /** `Option[Val]` as a value (format v2, track H): `Some(v)` → `right(v)`, `None` → `left(unit)`. */
  private def optVal(o: Option[Val]): Val = o match
    case Some(v) => VRight(v)
    case None => VLeft(VUnit)

  // ---- format v2 (Phase 7, track M): `MapRef`
  private def mapRefOf(v: Val): MapRef[IO, Int, Option[Val]] = v match
    case VMapRef(i) => h.maprefs(i)
    case _ => throw TypeError(s"not a MapRef handle: $v")

  private def keyOf(v: Val): Int = v match
    case VNat(n) if n <= Int.MaxValue => n.toInt
    case _ => throw TypeError(s"not an Int key: $v")

  private def setterOf(v: Val): (Boolean, Any => IO[Boolean]) = v match
    case VSetter(i) => h.setters(i)
    case _ => throw TypeError(s"not a setter handle: $v")

  /** The inverse of `optVal`. */
  private def valOpt(v: Val): Option[Val] = v match
    case VLeft(VUnit) => None
    case VRight(x) => Some(x)
    case _ => throw TypeError(s"not an Option value: $v")

  private def modPair(op: String, v: Val): (Option[Val], Val) = v match
    case VPair(a, b) => (valOpt(a), b)
    case other => throw TypeError(s"$op: the function must return a pair, got $other")

  private val valEq: cats.Eq[Val] = cats.Eq.fromUniversalEquals[Val]

  private def futOf(v: Val): (Future[Val], () => Future[Unit]) = v match
    case VFut(i) => h.futs(i)
    case _ => throw TypeError(s"not a future handle: $v")

  /** `Future#value` as a value (format v2, track P7D): `None` → `left(unit)`; `Success(v)` →
    * `right(right(v))`; `Failure(t)` with a code (`CodeOf`: a
    * `UserError`, or `TimeoutException`, as `attempt`) → `right(left(nat c))`; any other failure (a
    * library exception) → `right(left(unit))`.
    */
  private def pollVal(o: Option[scala.util.Try[Any]]): Val = o match
    case None => VLeft(VUnit)
    case Some(Success(v: Val)) => VRight(VRight(v))
    case Some(Success(())) => VRight(VRight(VUnit))
    case Some(Success(x)) => throw TypeError(s"not a value: $x")
    case Some(Failure(CodeOf(c))) => VRight(VLeft(VNat(c)))
    case Some(Failure(_)) => VRight(VLeft(VUnit))

  private def deferredOf(v: Val): (Int, Deferred[IO, Val]) = v match
    case VDeferred(i) => (i, h.deferreds(i))
    case _ => throw TypeError(s"not a deferred handle: $v")

  private def run(p: Prog, env: Env): IO[Val] = p match
    case Prog.Pure(a) => IO.pure(atom(a, env))
    case Prog.Raise(c) => IO.raiseError(UserError(c))
    case Prog.Delay(fn, a) => IO.delay(call(fn, atom(a, env)))
    case Prog.Bind(x, e, k) => run(e, env).flatMap(v => run(k, env + (x -> Bound.V(v))))
    case Prog.Seq(ps) => ps.tail.foldLeft(run(ps.head, env))((acc, q) => acc.flatMap(_ => run(q, env)))
    case Prog.Map(e, fn) => run(e, env).map(v => call(fn, v))
    case Prog.HandleErrorWith(e, x, k) =>
      run(e, env).handleErrorWith {
        case CodeOf(c) => run(k, env + (x -> Bound.V(VNat(c))))
        case t => IO.raiseError(t)
      }
    case Prog.Attempt(e) =>
      run(e, env).attempt.map {
        case Right(v) => VRight(v)
        case Left(CodeOf(c)) => VLeft(VNat(c))
        case Left(t) => throw t
      }
    case Prog.Uncancelable(q, body) => IO.uncancelable(poll => run(body, env + (q -> Bound.P(poll))))
    case Prog.Poll(q, e) =>
      env(q) match
        case Bound.P(poll) => poll(run(e, env))
        case _ => IO.raiseError(TypeError(s"'$q' is not a poll"))
    case Prog.OnCancel(e, fin, tag) =>
      run(e, env).onCancel(IO.delay(h.emit(ev("fin", "op" -> "onCancel", "tag" -> tag.toDouble))) *> run(fin, env).void)
    case Prog.GuaranteeCase(e, x, fin, tag) =>
      run(e, env).guaranteeCase { oc =>
        ocVal(oc).flatMap { o =>
          IO.delay(h.emit(ev("fin", "op" -> "guaranteeCase", "tag" -> tag.toDouble, "oc" -> Json.encodeVal(o)))) *>
            run(fin, env + (x -> Bound.V(o))).void
        }
      }
    case Prog.Canceled => IO.canceled.as(VUnit)
    case Prog.Cede => IO.cede.as(VUnit)
    case Prog.Start(e) => run(e, env).start.map(f => VFiber(h.fiberHandle(f)))
    case Prog.Join(f) => fiberOf(atom(f, env)).join.flatMap(ocVal)
    case Prog.Cancel(f) => fiberOf(atom(f, env)).cancel.as(VUnit)
    case Prog.RacePair(a, b) =>
      IO.racePair(run(a, env), run(b, env)).flatMap {
        case Left((oc, fb)) => ocVal(oc).map(o => VLeft(VPair(o, VFiber(h.fiberHandle(fb)))))
        case Right((fa, oc)) => ocVal(oc).map(o => VRight(VPair(VFiber(h.fiberHandle(fa)), o)))
      }
    case Prog.Sleep(ms) => IO.sleep(ms.millis).as(VUnit)
    case Prog.RefNew(a) => IO.ref(atom(a, env)).map(r => VRef(h.newRef(r)))
    case Prog.RefGet(r) => refOf(atom(r, env))._2.get
    case Prog.RefSet(r, a) =>
      locally {
        val (i, ref) = refOf(atom(r, env))
        val v = atom(a, env)
        ref.set(v) *> IO.delay { h.emit(ev("set", "ref" -> i, "v" -> Json.encodeVal(v))); VUnit }
      }
    case Prog.RefModify(r, fn) =>
      locally {
        refOf(atom(r, env))._2.modify { s =>
          call(fn, s) match
            case VPair(next, out) => (next, out)
            case other => throw TypeError(s"refModify: function $fn must return a pair, got $other")
        }
      }
    case Prog.DeferredNew => IO.deferred[Val].map(d => VDeferred(h.newDeferred(d)))
    case Prog.DeferredGet(d) => deferredOf(atom(d, env))._2.get
    case Prog.DeferredComplete(d, a) =>
      locally {
        val (i, dfd) = deferredOf(atom(d, env))
        val v = atom(a, env)
        dfd.complete(v).flatMap { ok =>
          IO.delay { h.emit(ev("complete", "deferred" -> i, "v" -> Json.encodeVal(v), "ok" -> ok)); VBool(ok) }
        }
      }
    case Prog.Async(cbs, fin, tag) =>
      IO.executionContext.flatMap { ec =>
        IO.async[Val] { cb =>
          IO.delay {
            val id = h.newAsync()
            h.emit(ev("asyncReg", "async" -> id))
            cbs.zipWithIndex.foreach { (c, i) =>
              val fire = () => {
                h.emit(ev("cb", "async" -> id, "i" -> i))
                cb(c.res.left.map(code => UserError(code)))
              }
              c.when match
                case When.Sync => fire()
                case When.Later => ec.execute(CbTask(s"cb$id.$i", fire))
            }
            fin.map(f => IO.delay(h.emit(ev("fin", "op" -> "async", "tag" -> tag.toDouble))) *> run(f, env).void)
          }
        }
      }
    case Prog.Never => IO.never[Val]
    case Prog.Case(on, l, lk, r, rk) =>
      locally {
        atom(on, env) match
          case VLeft(v) => run(lk, env + (l -> Bound.V(v)))
          case VRight(v) => run(rk, env + (r -> Bound.V(v)))
          case other => IO.raiseError(TypeError(s"case: not an either: $other"))
      }
    case Prog.Split(on, a, b, k) =>
      locally {
        atom(on, env) match
          case VPair(x, y) => run(k, env + (a -> Bound.V(x)) + (b -> Bound.V(y)))
          case other => IO.raiseError(TypeError(s"split: not a pair: $other"))
      }
    // ---- format v1
    case Prog.SyncStep(_, _) => IO.raiseError(TypeError("syncStep below the root")) // the decoder prevents this
    case Prog.Timeout(e, ms) => run(e, env).timeout(ms.millis)
    case Prog.TimeoutTo(e, ms, fb) => run(e, env).timeoutTo(ms.millis, run(fb, env))
    case Prog.QueueNew => Queue.unbounded[IO, Val].map(q => VQueue(h.newQueue(q)))
    case Prog.QueueOffer(q, a) => queueOf(atom(q, env)).offer(atom(a, env)).as(VUnit)
    case Prog.QueueTake(q) => queueOf(atom(q, env)).take
    case Prog.QueueTryTake(q) =>
      queueOf(atom(q, env)).tryTake.map {
        case Some(v) => VRight(v)
        case None => VLeft(VUnit)
      }
    case Prog.AllocatedCase(r) => res(r, env).allocatedCase.map(_._1)
    // ---- format v2: the `IO#` entry points (IO.scala:638, :641, :243, :228)
    case Prog.Race(a, b) =>
      run(a, env).race(run(b, env)).map {
        case Left(v) => VLeft(v)
        case Right(v) => VRight(v)
      }
    case Prog.RaceOutcome(a, b) =>
      run(a, env).raceOutcome(run(b, env)).flatMap {
        case Left(oc) => ocVal(oc).map(VLeft(_))
        case Right(oc) => ocVal(oc).map(VRight(_))
      }
    case Prog.Both(a, b) => run(a, env).both(run(b, env)).map { case (x, y) => VPair(x, y) }
    case Prog.BothOutcome(a, b) =>
      run(a, env).bothOutcome(run(b, env)).flatMap { case (oa, ob) =>
        ocVal(oa).flatMap(x => ocVal(ob).map(y => VPair(x, y)))
      }
    // ---- format v2 (Phase 6, track G)
    case Prog.Guarantee(e, fin, tag) =>
      run(e, env).guarantee(IO.delay(h.emit(ev("fin", "op" -> "guarantee", "tag" -> tag.toDouble))) *> run(fin, env).void)
    case Prog.Bracket(acq, x, use, rel, tag) =>
      run(acq, env).bracket(a => run(use, env + (x -> Bound.V(a)))) { a =>
        IO.delay(h.emit(ev("fin", "op" -> "bracket", "tag" -> tag.toDouble))) *> run(rel, env + (x -> Bound.V(a))).void
      }
    case Prog.BracketCase(acq, x, use, y, rel, tag) =>
      run(acq, env).bracketCase(a => run(use, env + (x -> Bound.V(a))))(caseRelease("bracketCase", x, y, rel, tag, env))
    case Prog.BracketFull(q, acq, x, use, y, rel, tag) =>
      IO.bracketFull[Val, Val](poll => run(acq, env + (q -> Bound.P(poll))))(a => run(use, env + (x -> Bound.V(a))))(
        caseRelease("bracketFull", x, y, rel, tag, env))

    // ---- format v2 (Phase 6, track M): `IO#memoize` (IO.scala:944-945)
    case Prog.Memoize(e) => run(e, env).memoize.map(get => VMemo(h.newMemo(get)))
    case Prog.MemoGet(m) => memoOf(atom(m, env))
    // ---- format v2 (Phase 6, track Res)
    case Prog.RUse(r, x, k) => res(r, env).use(v => run(k, env + (x -> Bound.V(v))))
    case Prog.RAllocated(r, x, k) =>
      res(r, env).allocated.flatMap { case (a, rel) => run(k, env + (x -> Bound.V(a))).flatMap(b => rel.as(b)) }
    // ---- format v2 (batch 6.3): `IO.parTraverseN` (IO.scala:1593-1594)
    case Prog.ParTraverseN(n, xs, x, f) =>
      IO.parTraverseN(n)(xs.map(atom(_, env)))(a => run(f, env + (x -> Bound.V(a))))
        .map(bs => bs.foldRight(VUnit: Val)((b, acc) => VPair(b, acc)))
    // ---- format v2 (Phase 7, track S): `std.Semaphore` (Semaphore.scala:130-277), `std.Mutex`
    // (Mutex.scala:68-93, LockQueue.scala:42-109)
    case Prog.SemNew(n) => Semaphore[IO](n).map(s => VSem(h.newSem(s)))
    case Prog.SemAcquireN(s, n) => semOf(atom(s, env)).acquireN(n).as(VUnit)
    case Prog.SemReleaseN(s, n) => semOf(atom(s, env)).releaseN(n).as(VUnit)
    case Prog.SemTryAcquireN(s, n) => semOf(atom(s, env)).tryAcquireN(n).map(VBool(_))
    case Prog.SemAvailable(s) => semOf(atom(s, env)).available.map(VNat(_))
    case Prog.SemCount(s) =>
      semOf(atom(s, env)).count.map(c => if (c >= 0) VRight(VNat(c)) else VLeft(VNat(-c)))
    case Prog.SemPermit(s, e) => semOf(atom(s, env)).permit.use(_ => run(e, env))
    case Prog.MutexNew => Mutex[IO].map(m => VMutex(h.newMutex(m)))
    case Prog.MutexLock(m, e) => mutexOf(atom(m, env)).lock.use(_ => run(e, env))
    // ---- format v2 (Phase 7, track Q): `Queue` factories (Queue.scala:74-228) and ops
    case Prog.QNew(kind, cap) => newQueueOf(kind, cap).map(q => VQueue(h.newQueue(q)))
    case Prog.QOffer(q, a) => queueOf(atom(q, env)).offer(atom(a, env)).as(VUnit)
    case Prog.QTryOffer(q, a) => queueOf(atom(q, env)).tryOffer(atom(a, env)).map(b => VBool(b))
    case Prog.QTake(q) => queueOf(atom(q, env)).take
    case Prog.QTryTake(q) =>
      queueOf(atom(q, env)).tryTake.map {
        case Some(v) => VRight(v)
        case None => VLeft(VUnit)
      }
    case Prog.QSize(q) => queueOf(atom(q, env)).size.map(n => VNat(n.toLong))
    case Prog.QTryTakeN(q, n) =>
      queueOf(atom(q, env)).tryTakeN(if (n == 0) None else Some(n)).map(listVal)
    // ---- format v2 (Phase 7, track L): std.CountDownLatch (CountDownLatch.scala:57-82),
    // std.CyclicBarrier (CyclicBarrier.scala:58-91)
    case Prog.CdlNew(n) => CountDownLatch[IO](n).map(l => VLatch(h.newLatch(l)))
    case Prog.CdlRelease(l) => latchOf(atom(l, env)).release.as(VUnit)
    case Prog.CdlAwait(l) => latchOf(atom(l, env)).await.as(VUnit)
    case Prog.CbNew(n) => CyclicBarrier[IO](n).map(b => VBarrier(h.newBarrier(b)))
    case Prog.CbAwait(b) => barrierOf(atom(b, env)).await.as(VUnit)
    // ---- format v2 (Phase 7, track V): std.Supervisor (Supervisor.scala:128-409)
    case Prog.SupUse(aw, rs, cv, x, k) =>
      SupervisorShim(aw, rs, cv).use(s => run(k, env + (x -> Bound.V(VSup(h.newSup(s))))))
    case Prog.Supervise(s, e) => supOf(atom(s, env)).supervise(run(e, env)).map(f => VFiber(h.fiberHandle(f)))
    // ---- format v2 (Phase 7, track P7D): std.Dispatcher (Dispatcher.scala:60-381). `Cpus` is set
    // to 1 (`DispatcherShim`), so the worker choice is fixed.
    case Prog.DUse(par, aw, x, k) =>
      DispatcherShim.oneCpu
      if DispatcherShim.cpus != 1 then
        throw new IllegalStateException("difftest: Dispatcher Cpus is not 1")
      (if par then Dispatcher.parallel[IO](aw) else Dispatcher.sequential[IO](aw))
        .use(d => run(k, env + (x -> Bound.V(VDisp(h.newDisp(d))))))
    case Prog.DSubmit(d, e) =>
      val fa = run(e, env)
      IO(dispOf(atom(d, env)).unsafeToFutureCancelable(fa)).map(p => VFut(h.newFut(p)))
    case Prog.DForget(d, e) =>
      val fa = run(e, env)
      IO(dispOf(atom(d, env)).unsafeRunAndForget(fa)).as(VUnit)
    case Prog.DCancel(f) =>
      IO(futOf(atom(f, env))._2()).map(c => VFut(h.newFut((c.asInstanceOf[Future[Val]], null))))
    case Prog.DPoll(f) => IO(futOf(atom(f, env))._1.value).map(o => pollVal(o))
    // ---- format v2 (Phase 7, track A): std.AtomicCell (AtomicCell.scala:48-240). `concurrent` is
    // `private[effect]`: it is the `of` of an `F` that is `Concurrent` but not `Async` (`:133-139`).
    case Prog.AcOf(k, v) =>
      val init = atom(v, env)
      (if k == 0 then AtomicCell[IO].of(init) else AtomicCell.concurrent[IO, Val](init)).map(c => VCell(h.newCell(c)))
    case Prog.AcEmpty => AtomicCell[IO].empty[Val](using valZero, IO.asyncForIO).map(c => VCell(h.newCell(c)))
    case Prog.AcGet(c) => cellOf(atom(c, env)).get
    case Prog.AcVal(op, c, v) =>
      val cell = cellOf(atom(c, env))
      val x = atom(v, env)
      if op == "acSet" then cell.set(x).as(VUnit) else cell.getAndSet(x)
    case Prog.AcFn(op, c, fn) =>
      val cell = cellOf(atom(c, env))
      op match
        case "acModify" => cell.modify(s => asPair(op, call(fn, s)))
        case "acUpdate" => cell.update(s => call(fn, s)).as(VUnit)
        case "acGetAndUpdate" => cell.getAndUpdate(s => call(fn, s))
        case _ => cell.updateAndGet(s => call(fn, s))
    case Prog.AcEval(op, c, x, e) =>
      val cell = cellOf(atom(c, env))
      def f(s: Val): IO[Val] = run(e, env + (x -> Bound.V(s)))
      op match
        case "acEvalModify" => cell.evalModify(s => f(s).map(v => asPair(op, v)))
        case "acEvalUpdate" => cell.evalUpdate(f).as(VUnit)
        case "acEvalGetAndUpdate" => cell.evalGetAndUpdate(f)
        case _ => cell.evalUpdateAndGet(f)
    // ---- format v2 (Phase 7, track H): std.NonEmptyHotswap, std.Hotswap (deprecated; `HotswapShim`)
    case Prog.HsUse(kind, r, x, k) =>
      def bind(v: Val): Env = env + (x -> Bound.V(v))
      kind match
        case 0 => NonEmptyHotswap[IO, Val](res(r.get, env)).use(hs => run(k, bind(VHs(h.newHs(0, hs)))))
        case 1 => NonEmptyHotswap.empty[IO, Val].use(hs => run(k, bind(VHs(h.newHs(1, hs)))))
        case 2 => HotswapShim.create.use(hs => run(k, bind(VHs(h.newHs(2, hs)))))
        case _ => HotswapShim.apply(res(r.get, env)).use { case (hs, v) => run(k, bind(VPair(VHs(h.newHs(2, hs)), v))) }
    case Prog.HsSwap(hv, r) =>
      hsOf(atom(hv, env)) match
        case (0, hs) => hs.asInstanceOf[NonEmptyHotswap[IO, Val]].swap(res(r, env)).as(VUnit)
        case (1, hs) => hs.asInstanceOf[NonEmptyHotswap[IO, Option[Val]]].swap(res(r, env).map(Some(_))).as(VUnit)
        case (_, hs) => HotswapShim.swap(hs, res(r, env))
    case Prog.HsGet(hv, y, e) =>
      def bind(v: Val): Env = env + (y -> Bound.V(v))
      hsOf(atom(hv, env)) match
        case (0, hs) => hs.asInstanceOf[NonEmptyHotswap[IO, Val]].get.use(v => run(e, bind(v)))
        case (1, hs) => hs.asInstanceOf[NonEmptyHotswap[IO, Option[Val]]].getOpt.use(o => run(e, bind(optVal(o))))
        case (_, hs) => HotswapShim.get(hs).use(o => run(e, bind(optVal(o))))
    // ---- format v2 (Phase 7, track M): std.MapRef (MapRef.scala, MapRefCompanionPlatform.scala).
    // Every op ends with one `.map(conv)` (the Lean glue `mrOut`).
    case Prog.MrNew(k, n, init) =>
      val im: Map[Int, Val] = Map.from(init.map((kk, a) => (kk.toInt, atom(a, env))))
      val mk: IO[MapRef[IO, Int, Option[Val]]] = k match
        case 0 => MapRef.ofConcurrentHashMap[IO, Int, Val]()
        case 1 => MapRef.inConcurrentHashMap[IO, IO, Int, Val]()
        case 2 => MapRef.apply[IO, Int, Val]
        case 3 => MapRef.ofScalaConcurrentTrieMap[IO, Int, Val]
        case 4 => MapRef.inScalaConcurrentTrieMap[IO, IO, Int, Val]
        case 5 => MapRef.ofSingleImmutableMap[IO, Int, Val](im)
        case 6 => MapRef.inSingleImmutableMap[IO, IO, Int, Val](im)
        case 7 => MapRef.ofShardedImmutableMap[IO, Int, Val](n)
        case _ => MapRef.inShardedImmutableMap[IO, IO, Int, Val](n)
      mk.map(m => VMapRef(h.newMapRef(m)))
    case Prog.MrVal(op, mv, kv, d, v) =>
      val m = mapRefOf(atom(mv, env))
      val k = keyOf(atom(kv, env))
      val x = v.map(atom(_, env)).getOrElse(VUnit)
      d.map(atom(_, env)) match
        case Some(dv) =>
          val r = MapRef.mapRefOptionSyntax(m).withDefaultValue(dv)(using valEq, IO.asyncForIO)(k)
          op match
            case "mrGet" => r.get.map(y => y)
            case "mrSet" => r.set(x).map(_ => VUnit)
            case _ => r.getAndSet(x).map(y => y)
        case None =>
          op match
            case "mrGet" => m(k).get.map(optVal)
            case "mrSet" => m(k).set(valOpt(x)).map(_ => VUnit)
            case "mrGetAndSet" => m(k).getAndSet(valOpt(x)).map(optVal)
            case "mrUnsetKey" => MapRef.mapRefOptionSyntax(m).unsetKey(k).map(_ => VUnit)
            case "mrSetKeyValue" => MapRef.mapRefOptionSyntax(m).setKeyValue(k, x).map(_ => VUnit)
            case _ => MapRef.mapRefOptionSyntax(m).getAndSetKeyValue(k, x).map(optVal)
    case Prog.MrFn(op, mv, kv, d, fn) =>
      val m = mapRefOf(atom(mv, env))
      val k = keyOf(atom(kv, env))
      d.map(atom(_, env)) match
        case Some(dv) =>
          val r = MapRef.mapRefOptionSyntax(m).withDefaultValue(dv)(using valEq, IO.asyncForIO)(k)
          def f1(s: Val): Val = call(fn, s)
          def f2(s: Val): (Val, Val) = asPair(op, call(fn, s))
          op match
            case "mrUpdate" => r.update(f1).map(_ => VUnit)
            case "mrModify" => r.modify(f2).map(y => y)
            case "mrTryUpdate" => r.tryUpdate(f1).map(VBool(_))
            case "mrTryModify" => r.tryModify(f2).map(optVal)
            case "mrGetAndUpdate" => r.getAndUpdate(f1).map(y => y)
            case "mrUpdateAndGet" => r.updateAndGet(f1).map(y => y)
            case "mrModifyState" => r.modifyState(cats.data.State(f2)).map(y => y)
            case _ => r.tryModifyState(cats.data.State(f2)).map(optVal)
        case None =>
          def f1(o: Option[Val]): Option[Val] = valOpt(call(fn, optVal(o)))
          def f2(o: Option[Val]): (Option[Val], Val) = modPair(op, call(fn, optVal(o)))
          op match
            case "mrUpdate" => m(k).update(f1).map(_ => VUnit)
            case "mrModify" => m(k).modify(f2).map(y => y)
            case "mrTryUpdate" => m(k).tryUpdate(f1).map(VBool(_))
            case "mrTryModify" => m(k).tryModify(f2).map(optVal)
            case "mrGetAndUpdate" => m(k).getAndUpdate(f1).map(optVal)
            case "mrUpdateAndGet" => m(k).updateAndGet(f1).map(optVal)
            case "mrModifyState" => m(k).modifyState(cats.data.State(f2)).map(y => y)
            case "mrTryModifyState" => m(k).tryModifyState(cats.data.State(f2)).map(optVal)
            case "mrUpdateKeyValueIfSet" =>
              MapRef.mapRefOptionSyntax(m).updateKeyValueIfSet(k, y => call(fn, y)).map(_ => VUnit)
            case _ =>
              MapRef.mapRefOptionSyntax(m).modifyKeyValueIfSet(k, y => asPair(op, call(fn, y))).map(optVal)
    // format v2 (Phase 8, track N4): `IOLocal`
    case Prog.LocalNew(v) => IOLocal(atom(v, env)).map(l => VLocal(h.newLocal(l)))
    case Prog.LocalOp(i, lv, v, fn) =>
      val l = localOf(atom(lv, env))
      i match
        case 0 => l.get
        case 1 => l.set(atom(v, env)).as(VUnit)
        case 2 => l.reset.as(VUnit)
        case 3 => l.update(s => localFn(call(fn, s))).as(VUnit)
        case 4 => l.modify(s => localFn(asPair("localModify", call(fn, s))))
        case 5 => l.getAndSet(atom(v, env))
        case _ => l.getAndReset
    case Prog.MrAccess(mv, kv, d, x, st, e) =>
      val m = mapRefOf(atom(mv, env))
      val k = keyOf(atom(kv, env))
      def go(o: Val, set: Any => IO[Boolean], opt: Boolean): IO[Val] =
        run(e, env + (x -> Bound.V(o)) + (st -> Bound.V(VSetter(h.newSetter(opt, set)))))
      d.map(atom(_, env)) match
        case Some(dv) =>
          MapRef.mapRefOptionSyntax(m).withDefaultValue(dv)(using valEq, IO.asyncForIO)(k).access
            .flatMap((o, set) => go(o, set.asInstanceOf[Any => IO[Boolean]], false))
        case None => m(k).access.flatMap((o, set) => go(optVal(o), set.asInstanceOf[Any => IO[Boolean]], true))
    case Prog.MrSetter(sv, v) =>
      val (opt, set) = setterOf(atom(sv, env))
      val x = atom(v, env)
      IO.pure[Any](if opt then valOpt(x) else x).flatMap(set).map(VBool(_))
    case Prog.HsClear(hv) =>
      hsOf(atom(hv, env)) match
        case (1, hs) => hs.asInstanceOf[NonEmptyHotswap[IO, Option[Val]]].clear.as(VUnit)
        case (2, hs) => HotswapShim.clear(hs).as(VUnit)
        case _ => throw TypeError("hsClear: not an Option hotswap")
    // ---- format v2 (Phase 7, track D): std.Dequeue (Dequeue.scala:71-85, 287-502), std.PQueue
    // (PQueue.scala:57-68, 217-270)
    case Prog.DqNew(cap, unb) =>
      (if unb then Dequeue.unbounded[IO, Val] else Dequeue.bounded[IO, Val](cap)).map(q => VDq(h.newDq(q)))
    case Prog.DqOp(i, q, v) => dqOp(i, dqOf(atom(q, env)), atom(v, env))
    case Prog.PqNew(cap, unb) =>
      (if unb then PQueue.unbounded[IO, Val](using IO.asyncForIO, valOrder)
       else PQueue.bounded[IO, Val](cap)(using IO.asyncForIO, valOrder)).map(q => VPq(h.newPq(q)))
    case Prog.PqOp(i, q, v) => pqOp(i, pqOf(atom(q, env)), atom(v, env))

  /** The factory of a `qNew` kind (format v2, track Q). The `*Conc` kinds are the private
    * `Concurrent` factories (`Queue.scala:93-110`), reachable here because this file is in
    * package `cats.effect`.
    */
  private def newQueueOf(kind: String, cap: Int): IO[Queue[IO, Val]] = kind match
    case "bounded" => Queue.bounded[IO, Val](cap)
    case "dropping" => Queue.dropping[IO, Val](cap)
    case "circularBuffer" => Queue.circularBuffer[IO, Val](cap)
    case "synchronous" => Queue.synchronous[IO, Val]
    case "unbounded" => Queue.unbounded[IO, Val]
    case "boundedConc" => Queue.boundedForConcurrent[IO, Val](cap)
    case "unboundedConc" => Queue.unboundedForConcurrent[IO, Val]
    case "droppingConc" => Queue.droppingForConcurrent[IO, Val](cap)
    case other => IO.raiseError(TypeError(s"qNew: unknown kind $other"))

  /** `(a, oc) => ocVal(oc).flatMap(o => IO.delay(emit fin) *> run(rel, env + x + y).void)` (format v2). */
  private def caseRelease(op: String, x: String, y: String, rel: Prog, tag: Long, env: Env)
      : (Val, Outcome[IO, Throwable, Val]) => IO[Unit] =
    (a, oc) =>
      ocVal(oc).flatMap { o =>
        IO.delay(h.emit(ev("fin", "op" -> op, "tag" -> tag.toDouble, "oc" -> Json.encodeVal(o)))) *>
          run(rel, env + (x -> Bound.V(a)) + (y -> Bound.V(o))).void
      }

  /** A `Resource[IO, Val]`. Each case is one fixed `Resource` term. */
  private def res(r: Res, env: Env): Resource[IO, Val] = r match
    case Res.RPure(a) => Resource.pure[IO, Val](atom(a, env))
    case Res.REval(e) => Resource.eval(run(e, env))
    case Res.RMake(acq, x, rel) => Resource.make(run(acq, env))(a => run(rel, env + (x -> Bound.V(a))).void)
    case Res.RFlatMap(r0, x, k) => res(r0, env).flatMap(v => res(k, env + (x -> Bound.V(v))))
    case Res.RBoth(a, b) => res(a, env).both(res(b, env)).map { case (x, y) => VPair(x, y) }
    // Phase 8, track N5: the `flatMap` function of the enclosing `RFlatMap` throws (CE-0145)
    case Res.RThrow(c) => throw UserError(c)
    // Phase 8, track N6: `Resource#guaranteeCase` with a `fin` that may throw (CE-0146)
    case Res.RGuaranteeCase(r0, succ, other) =>
      res(r0, env).guaranteeCase {
        // `Resource#map` (`Resource.scala:396-397`): `flatMap(a => Resource.pure(()))`
        case Outcome.Succeeded(_) => res(succ, env).map(_ => ())
        case _ => res(other, env).map(_ => ())
      }
