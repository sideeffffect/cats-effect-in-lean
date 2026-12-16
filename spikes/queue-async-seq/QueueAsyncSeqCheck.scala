//> using scala 3.3.7
//> using dep org.typelevel::cats-effect:3.7.1
//> using dep org.typelevel::cats-effect-testkit:3.7.1

// Phase 8 batch 8.12, track Q7: real-library check of the statement
// `std.Queue.Async.seqSpec` (Props/Phase7/Queue.lean `asyncSeqSpec`), before the proof.
// Copy of spikes/queue-conc-seq with the Async kinds.
//
// The model harness (`rootIO k [s] [] (.join [0])`): `q <- factory(k)`; start one fiber that runs
// the script; join it (record `joined`); cancel it; drain with `tryTake` until `None` (record
// `drained x`). Each op other than `cede` runs as `IO.uncancelable(poll => poll(op).map(record))`;
// `offer x` records `offerStart x` inside the mask before `poll(offer(x))`.
// Event tags: offered 0, took 1, tryTook 2, tryOffered 3, drained 4, size 5, offerStart 6, joined 7.
// Statement (`specRun (ruleOf k)`): the events are those of a sequential FIFO queue with the
// capacity rule of the kind, and the run blocks exactly where `specRun` says, else it ends
// `Succeeded(())` -- for every schedule.
// Kinds (`AsyncAny`): bounded(2..4) and bounded(65533) (BoundedAsyncQueue, Queue.scala:78-81),
// dropping(2..3) (DroppingAsyncQueue, Queue.scala:112-118), unbounded (UnboundedAsyncQueue,
// Queue.scala:160-167). Queue.bounded[IO] picks the Async class for 1 < n < 65534. Scripts: all scripts of length 0..4 over offer, tryOffer, take, tryTake,
// size, cede (offered values are fresh: 1, 2, 3, ...).
// Schedules: (1) a FIFO executor; (2) TestControl with 2 seeds; (3) the default runtime, 64 runs at a
// time (blocked = no result within 200 ms).
//
// Last line: `CHECK OK asyncSeqSpec` when every run meets the statement.

package cats.effect.queueasyncseq

import cats.effect.*
import cats.effect.std.Queue
import cats.effect.testkit.TestControl
import cats.effect.unsafe.{IORuntime, IORuntimeConfig, Scheduler}
import cats.syntax.all.*
import cats.effect.syntax.all.*
import scala.collection.mutable
import scala.concurrent.ExecutionContext
import scala.concurrent.duration.*

object QueueAsyncSeqCheck extends IOApp.Simple:

  enum Op:
    case Offer(x: Int)
    case TryOffer(x: Int)
    case Take, TryTake, Size, Cede

  enum Rule:
    case Block(c: Int)
    case Drop(c: Int)
    case Circular(c: Int)
    case Sync

  type Ev = (Int, Any)
  type Rec = mutable.ListBuffer[Ev]

  final case class Kind(name: String, rule: Rule, make: IO[Queue[IO, Int]])

  val kinds: List[Kind] =
    List(2, 3, 4, 65533).map(c => Kind(s"bounded($c)", Rule.Block(c), Queue.bounded[IO, Int](c))) ++
      List(2, 3).map(c => Kind(s"dropping($c)", Rule.Drop(c), Queue.dropping[IO, Int](c))) ++
      List(Kind("unbounded", Rule.Block(Int.MaxValue), Queue.unbounded[IO, Int]))

  /** The class behind a kind (the check is only valid for the Async family). */
  def className(k: Kind): IO[String] = k.make.map(_.getClass.getSimpleName)

  def prog(k: Kind, ops: List[Op], rec: Rec): IO[Unit] =
    def r(t: Int, x: Any): IO[Unit] = IO(rec += ((t, x))).void
    k.make.flatMap { q =>
      val script = ops.traverse_ {
        case Op.Offer(x) => IO.uncancelable(poll => r(6, x) >> poll(q.offer(x)) >> r(0, x))
        case Op.TryOffer(x) => IO.uncancelable(poll => poll(q.tryOffer(x)).flatMap(b => r(3, (x, b))))
        case Op.Take => IO.uncancelable(poll => poll(q.take).flatMap(a => r(1, a)))
        case Op.TryTake => IO.uncancelable(poll => poll(q.tryTake).flatMap(a => r(2, a)))
        case Op.Size => IO.uncancelable(poll => poll(q.size).flatMap(n => r(5, n)))
        case Op.Cede => IO.cede
      }
      def drain: IO[Unit] = q.tryTake.flatMap {
        case Some(a) => r(4, a) >> drain
        case None => IO.unit
      }
      for
        f <- script.start
        oc <- f.join
        _ <- r(7, oc.isSuccess)
        _ <- f.cancel
        _ <- drain
      yield ()
    }

  /** `specRun`: the events, and `true` if the run blocks. */
  def spec(rule: Rule, ops: List[Op]): (List[Ev], Boolean) =
    var q = Vector.empty[Int]
    val out = mutable.ListBuffer.empty[Ev]
    def room(c: Int) = q.length < c
    val it = ops.iterator
    while it.hasNext do
      it.next() match
        case Op.Offer(x) =>
          rule match
            case Rule.Block(c) => if room(c) then { q :+= x; out += ((6, x)); out += ((0, x)) } else { out += ((6, x)); return (out.toList, true) }
            case Rule.Drop(c) => if room(c) then q :+= x; out += ((6, x)); out += ((0, x))
            case Rule.Circular(c) => q = (if room(c) then q else q.tail) :+ x; out += ((6, x)); out += ((0, x))
            case Rule.Sync => out += ((6, x)); return (out.toList, true)
        case Op.TryOffer(x) =>
          val b = rule match
            case Rule.Block(c) => if room(c) then { q :+= x; true } else false
            case Rule.Drop(c) => if room(c) then { q :+= x; true } else false
            case Rule.Circular(c) => q = (if room(c) then q else q.tail) :+ x; true
            case Rule.Sync => false
          out += ((3, (x, b)))
        case Op.Take => if q.nonEmpty then { out += ((1, q.head)); q = q.tail } else return (out.toList, true)
        case Op.TryTake => out += ((2, q.headOption)); if q.nonEmpty then q = q.tail
        case Op.Size => out += ((5, q.length))
        case Op.Cede => ()
    out += ((7, true))
    q.foreach(a => out += ((4, a)))
    (out.toList, false)

  def fifo[A](io: IO[A], maxSteps: Int = 1000000): (Option[Either[Throwable, A]], Boolean) =
    val ready = mutable.ArrayDeque.empty[Runnable]
    val ec = new ExecutionContext:
      def execute(r: Runnable): Unit = ready.append(r)
      def reportFailure(t: Throwable): Unit = ()
    val sched = new Scheduler:
      def sleep(d: FiniteDuration, t: Runnable): Runnable = sys.error("no timers in this check")
      def nowMillis(): Long = 0L
      def monotonicNanos(): Long = 0L
    val rt = IORuntime(ec, ec, sched, () => (), IORuntimeConfig())
    var res: Option[Either[Throwable, A]] = None
    io.unsafeRunAsync(r => res = Some(r))(rt)
    var steps = 0
    while res.isEmpty && ready.nonEmpty && steps < maxSteps do
      ready.removeHead().run()
      steps += 1
    (res, ready.isEmpty)

  val shapes: List[Int => Op] =
    List(Op.Offer(_), Op.TryOffer(_), _ => Op.Take, _ => Op.TryTake, _ => Op.Size, _ => Op.Cede)

  /** All scripts of length 0..n; offered values are fresh. */
  def scripts(n: Int): List[List[Op]] =
    (0 to n).toList.flatMap(len => List.fill(len)(shapes).sequence).map(_.zipWithIndex.map((f, i) => f(i + 1)))

  val run: IO[Unit] = kinds.traverse(k => className(k).flatMap(n => IO.println(s"${k.name}: $n"))) >> run0

  val run0: IO[Unit] =
    val cases = for k <- kinds; ops <- scripts(4) yield (k, ops)
    var bad = 0
    var okFifo = 0
    cases.foreach { case (k, ops) =>
      val rec: Rec = mutable.ListBuffer.empty
      val (res, idle) = fifo(prog(k, ops, rec))
      val (t, blocks) = spec(k.rule, ops)
      val ok = rec.toList == t && (if blocks then res.isEmpty && idle else res == Some(Right(())))
      if ok then okFifo += 1 else { bad += 1; if bad < 20 then println(s"FIFO FAIL ${k.name} $ops: rec=${rec.toList} spec=$t res=$res") }
    }
    println(s"FIFO: $okFifo/${cases.length} meet the statement")
    val seeds = 1 to 2
    val tc = cases.flatMap(c => seeds.map(s => (c, s))).traverse { case ((k, ops), seed) =>
      val rec: Rec = mutable.ListBuffer.empty
      val (t, blocks) = spec(k.rule, ops)
      TestControl.execute(prog(k, ops, rec), seed = Some(java.util.Base64.getEncoder.encodeToString(seed.toString.getBytes))).flatMap { ctl =>
        ctl.tickAll >> ctl.results.map { r =>
          val ok = rec.toList == t && (if blocks then r.isEmpty else r == Some(Outcome.succeeded[cats.Id, Throwable, Unit](())))
          if !ok then println(s"TC FAIL seed $seed ${k.name} $ops: rec=${rec.toList} spec=$t res=$r")
          ok
        }
      }
    }
    val real = cases.parTraverseN(64) { case (k, ops) =>
      val rec: Rec = mutable.ListBuffer.empty
      val (t, blocks) = spec(k.rule, ops)
      prog(k, ops, rec).timeout(if blocks then 200.millis else 5.seconds).attempt.map { r =>
        val got = rec.synchronized(rec.toList)
        val ok = (if blocks then r.left.exists(_.isInstanceOf[java.util.concurrent.TimeoutException])
                  else r == Right(())) && got == t
        if !ok then println(s"REAL FAIL ${k.name} $ops: rec=$got spec=$t res=$r")
        ok
      }
    }
    for
      tcRes <- tc
      _ <- IO.println(s"TestControl (${seeds.length} seeds): ${tcRes.count(identity)}/${tcRes.length} meet the statement")
      realRes <- real
      _ <- IO.println(s"default runtime: ${realRes.count(identity)}/${realRes.length} meet the statement")
      allOk = bad == 0 && tcRes.forall(identity) && realRes.forall(identity)
      _ <- IO.println(if allOk then "CHECK OK asyncSeqSpec" else "CHECK FAILED asyncSeqSpec")
    yield ()
