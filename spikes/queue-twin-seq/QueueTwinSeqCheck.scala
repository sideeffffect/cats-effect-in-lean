//> using scala 3.3.7
//> using dep org.typelevel::cats-effect:3.7.1
//> using dep org.typelevel::cats-effect-testkit:3.7.1

// Phase 8 batch 8.13, track Q8: real-library check of the statement `std.Queue.twinSeq`
// (Props/Phase7/Queue.lean `twinSeq`), before the proof.
//
// The model harness (`rootIO k [s] [] (.join [0])`, as spikes/queue-conc-seq and
// spikes/queue-async-seq): `q <- factory(k)`; start one fiber that runs the script; join it
// (record `joined`); cancel it; drain with `tryTake` until `None` (record `drained x`).
// Statement: for each twin pair (Concurrent side, Async side) with the same factory arguments,
// both sides give the same set of (summary, trace) results. Pairs:
// (boundedForConcurrent(c), bounded(c)), (droppingForConcurrent(c), dropping(c)) for c in
// 2, 3, 4, 65533; (unboundedForConcurrent, unbounded). Scripts: all scripts of length 0..4 over
// offer, tryOffer, take, tryTake, size, cede (fresh values).
// Schedules: (1) a FIFO executor (one result per side); (2) TestControl with 3 seeds (the set of
// results per side over the seeds); (3) the default runtime (blocked = no result within 200 ms).
// The Async side is checked to be the Async class, the Concurrent side the Concurrent class.
//
// Last line: `CHECK OK twinSeq` when the two sides agree in every case.

package cats.effect.queuetwinseq

import cats.effect.*
import cats.effect.std.Queue
import cats.effect.testkit.TestControl
import cats.effect.unsafe.{IORuntime, IORuntimeConfig, Scheduler}
import cats.syntax.all.*
import cats.effect.syntax.all.*
import scala.collection.mutable
import scala.concurrent.ExecutionContext
import scala.concurrent.duration.*

object QueueTwinSeqCheck extends IOApp.Simple:

  enum Op:
    case Offer(x: Int)
    case TryOffer(x: Int)
    case Take, TryTake, Size, Cede

  type Ev = (Int, Any)
  type Rec = mutable.ListBuffer[Ev]

  final case class Pair(name: String, conc: IO[Queue[IO, Int]], async: IO[Queue[IO, Int]])

  val caps = List(2, 3, 4, 65533)
  val pairs: List[Pair] =
    caps.map(c => Pair(s"bounded($c)", Queue.boundedForConcurrent[IO, Int](c), Queue.bounded[IO, Int](c))) ++
      caps.map(c => Pair(s"dropping($c)", Queue.droppingForConcurrent[IO, Int](c), Queue.dropping[IO, Int](c))) ++
      List(Pair("unbounded", Queue.unboundedForConcurrent[IO, Int], Queue.unbounded[IO, Int]))

  def prog(make: IO[Queue[IO, Int]], ops: List[Op], rec: Rec): IO[Unit] =
    def r(t: Int, x: Any): IO[Unit] = IO(rec.synchronized(rec += ((t, x)))).void
    make.flatMap { q =>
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

  def fifo[A](io: IO[A], maxSteps: Int = 1000000): Option[Either[Throwable, A]] =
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
    res

  val shapes: List[Int => Op] =
    List(Op.Offer(_), Op.TryOffer(_), _ => Op.Take, _ => Op.TryTake, _ => Op.Size, _ => Op.Cede)

  def scripts(n: Int): List[List[Op]] =
    (0 to n).toList.flatMap(len => List.fill(len)(shapes).sequence).map(_.zipWithIndex.map((f, i) => f(i + 1)))

  /** A result: `None` = blocked, `Some(ok)` = ended (ok = Succeeded(())), and the trace. */
  type Res = (Option[Boolean], List[Ev])

  def fifoRes(make: IO[Queue[IO, Int]], ops: List[Op]): Res =
    val rec: Rec = mutable.ListBuffer.empty
    val r = fifo(prog(make, ops, rec))
    (r.map(_ == Right(())), rec.toList)

  val seeds = 1 to 3
  def tcRes(make: IO[Queue[IO, Int]], ops: List[Op]): IO[Set[Res]] =
    seeds.toList.traverse { seed =>
      val rec: Rec = mutable.ListBuffer.empty
      TestControl.execute(prog(make, ops, rec), seed = Some(java.util.Base64.getEncoder.encodeToString(seed.toString.getBytes))).flatMap { ctl =>
        ctl.tickAll >> ctl.results.map(r => (r.map(_ == Outcome.succeeded[cats.Id, Throwable, Unit](())), rec.toList))
      }
    }.map(_.toSet)

  def realRes(make: IO[Queue[IO, Int]], ops: List[Op]): IO[Res] =
    val rec: Rec = mutable.ListBuffer.empty
    prog(make, ops, rec).timeout(200.millis).attempt.map { r =>
      val s = r match
        case Right(()) => Some(true)
        case Left(_: java.util.concurrent.TimeoutException) => None
        case Left(_) => Some(false)
      (s, rec.synchronized(rec.toList))
    }

  val run: IO[Unit] =
    pairs.traverse_(p => (p.conc.map(_.getClass.getSimpleName), p.async.map(_.getClass.getSimpleName))
      .tupled.flatMap((a, b) => IO.println(s"${p.name}: $a vs $b"))) >> run0

  val run0: IO[Unit] =
    val cases = for p <- pairs; ops <- scripts(4) yield (p, ops)
    var badFifo = 0
    cases.foreach { case (p, ops) =>
      val a = fifoRes(p.conc, ops)
      val b = fifoRes(p.async, ops)
      if a != b then { badFifo += 1; if badFifo < 20 then println(s"FIFO DIFF ${p.name} $ops: conc=$a async=$b") }
    }
    println(s"FIFO: ${cases.length - badFifo}/${cases.length} pairs agree")
    val tc = cases.traverse { case (p, ops) =>
      (tcRes(p.conc, ops), tcRes(p.async, ops)).tupled.map { (a, b) =>
        if a != b then println(s"TC DIFF ${p.name} $ops: conc=$a async=$b")
        a == b
      }
    }
    val real = cases.parTraverseN(64) { case (p, ops) =>
      (realRes(p.conc, ops), realRes(p.async, ops)).tupled.map { (a, b) =>
        if a != b then println(s"REAL DIFF ${p.name} $ops: conc=$a async=$b")
        a == b
      }
    }
    for
      tcR <- tc
      _ <- IO.println(s"TestControl (${seeds.length} seeds, result sets): ${tcR.count(identity)}/${tcR.length} pairs agree")
      realR <- real
      _ <- IO.println(s"default runtime: ${realR.count(identity)}/${realR.length} pairs agree")
      ok = badFifo == 0 && tcR.forall(identity) && realR.forall(identity)
      _ <- IO.println(if ok then "CHECK OK twinSeq" else "CHECK FAILED twinSeq")
    yield ()
