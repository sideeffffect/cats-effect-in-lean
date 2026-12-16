//> using scala 3.3.7
//> using dep org.typelevel::cats-effect:3.7.1
//> using dep org.typelevel::cats-effect-testkit:3.7.1

// Phase 8 batch 8.15, track Q10: real-library check of `std.Queue.twinSeq.finite`
// (Props/Phase7/Queue.lean `twinSeqFinite`): statement 6 for the bounded and the dropping pair,
// with no bound on the number of adds, before the proof (review batch 34 N1). Copy of
// QueueTwinSeqOrdinaryCheck.scala (track Q9) without the unbounded pair and with other scripts:
// (a) all scripts of length 0..4;
// (b) 3000 random scripts of length 5..12 (seed 101, fresh values);
// (c) 40 offer-heavy scripts: n offers or tryOffers (n in 10..2000), mixed with takes, then
//     tryTakes (the bounded side blocks when it is full; the dropping side drops);
// (d) 4 long random scripts: 200000 ops, mostly adds, some takes (the bounded side blocks when it
//     is full, the dropping side drops and goes on);
// (e) 2 long alternating scripts: 200000 ops, each add (offer or tryOffer) followed by a take or
//     tryTake, so the queue never holds more than one element and every pair runs 100000 adds (1000000 ops ran out of heap in TestControl).
// Pairs: caps 2, 3, 4, 7, 100, 65533; schedules: FIFO executor, TestControl with 3 seeds (result
// sets), the default runtime (blocked = no result in 200 ms, 20 s for the long scripts; a pair
// that differs is run again, alone, with a longer timeout).
//
// Last line: `CHECK OK twinSeqFinite` when the two sides agree in every case.

package cats.effect.queuetwinseqfinite

import cats.effect.*
import cats.effect.std.Queue
import cats.effect.testkit.TestControl
import cats.effect.unsafe.{IORuntime, IORuntimeConfig, Scheduler}
import cats.syntax.all.*
import cats.effect.syntax.all.*
import scala.collection.mutable
import scala.concurrent.ExecutionContext
import scala.concurrent.duration.*

object QueueTwinSeqFiniteCheck extends IOApp.Simple:

  enum Op:
    case Offer(x: Int)
    case TryOffer(x: Int)
    case Take, TryTake, Size, Cede

  type Ev = (Int, Any)
  type Rec = mutable.ListBuffer[Ev]

  final case class Pair(name: String, conc: IO[Queue[IO, Int]], async: IO[Queue[IO, Int]])

  val caps = List(2, 3, 4, 7, 100, 65533)
  val pairs: List[Pair] =
    caps.map(c => Pair(s"bounded($c)", Queue.boundedForConcurrent[IO, Int](c), Queue.bounded[IO, Int](c))) ++
      caps.map(c => Pair(s"dropping($c)", Queue.droppingForConcurrent[IO, Int](c), Queue.dropping[IO, Int](c)))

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

  def fifo[A](io: IO[A], maxSteps: Int = 100000000): Option[Either[Throwable, A]] =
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

  def realRes(make: IO[Queue[IO, Int]], ops: List[Op], limit: FiniteDuration = 200.millis): IO[Res] =
    val rec: Rec = mutable.ListBuffer.empty
    prog(make, ops, rec).timeout(limit).attempt.map { r =>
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
    val rnd = new scala.util.Random(101)
    val randomScripts: List[List[Op]] = List.fill(3000) {
      val len = 5 + rnd.nextInt(8)
      List.tabulate(len)(i => shapes(rnd.nextInt(shapes.length))(i + 1))
    }
    val heavyScripts: List[List[Op]] = List.tabulate(40) { j =>
      val n = 10 + rnd.nextInt(1991)
      val body = List.tabulate(n) { i =>
        rnd.nextInt(10) match
          case 0 => Op.Take
          case 1 => Op.TryOffer(i + 1)
          case 2 => Op.Size
          case _ => Op.Offer(i + 1)
      }
      body ++ List.fill(1 + rnd.nextInt(5))(Op.TryTake)
    }
    val longScripts: List[List[Op]] = List.tabulate(4) { j =>
      List.tabulate(200000) { i =>
        rnd.nextInt(12) match
          case 0 | 1 | 2 | 3 => Op.Take
          case 4 => Op.TryTake
          case 5 => Op.TryOffer(i + 1)
          case 6 if j % 2 == 0 => Op.Size
          case _ => Op.Offer(i + 1)
      }
    }
    val altScripts: List[List[Op]] = List.tabulate(2) { j =>
      List.tabulate(100000) { i =>
        val add = if rnd.nextInt(4) == 0 then Op.TryOffer(i + 1) else Op.Offer(i + 1)
        val rm = if j == 0 then Op.Take else (if rnd.nextBoolean() then Op.Take else Op.TryTake)
        List(add, rm)
      }.flatten
    }
    val all0 = scripts(4) ++ randomScripts ++ heavyScripts ++ longScripts
    val longScripts0 = longScripts
    val all = all0 ++ altScripts
    val longSet = (longScripts0 ++ altScripts).toSet
    println(s"scripts: ${all.length} (exhaustive ${scripts(4).length}, random ${randomScripts.length}, heavy ${heavyScripts.length}, long ${longScripts.length}, alternating ${altScripts.length})")
    println(s"adds in the long scripts: ${(longScripts ++ altScripts).map(_.count { case Op.Offer(_) | Op.TryOffer(_) => true; case _ => false }).mkString(", ")}")
    val cases = for p <- pairs; ops <- all yield (p, ops)
    var badFifo = 0
    cases.foreach { case (p, ops) =>
      val a = fifoRes(p.conc, ops)
      val b = fifoRes(p.async, ops)
      if a != b then { badFifo += 1; if badFifo < 20 then println(s"FIFO DIFF ${p.name} $ops: conc=$a async=$b") }
    }
    println(s"FIFO: ${cases.length - badFifo}/${cases.length} pairs agree")
    val tc = cases.traverse { case (p, ops) =>
      (tcRes(p.conc, ops), tcRes(p.async, ops)).tupled.map { (a, b) =>
        if a != b then println(s"TC DIFF ${p.name} ${ops.take(20)}: conc=$a async=$b")
        a == b
      }
    }
    // A 200 ms timeout can cut a run that is only slow (CPU load, the eager 65533-cell buffer of
    // the Async side). A pair that differs is run again, alone, with a 5 s timeout.
    val retried = new java.util.concurrent.atomic.AtomicInteger(0)
    val real = cases.parTraverseN(64) { case (p, ops) =>
      val lim = if longSet(ops) then 20.seconds else 200.millis
      (realRes(p.conc, ops, lim), realRes(p.async, ops, lim)).tupled.map(_ == _)
    }.flatMap { first =>
      cases.zip(first).traverse { case ((p, ops), ok) =>
        if ok then IO.pure(true)
        else
          retried.incrementAndGet()
          {
            val lim = if longSet(ops) then 120.seconds else 5.seconds
            (realRes(p.conc, ops, lim), realRes(p.async, ops, lim))
          }.tupled.map { (a, b) =>
            if a != b then println(s"REAL DIFF ${p.name} ${ops.take(20)}: conc=$a async=$b")
            a == b
          }
      }
    }
    for
      tcR <- tc
      _ <- IO.println(s"TestControl (${seeds.length} seeds, result sets): ${tcR.count(identity)}/${tcR.length} pairs agree")
      realR <- real
      _ <- IO.println(s"default runtime: ${realR.count(identity)}/${realR.length} pairs agree (${retried.get} pairs run again with a longer timeout)")
      ok = badFifo == 0 && tcR.forall(identity) && realR.forall(identity)
      _ <- IO.println(if ok then "CHECK OK twinSeqFinite" else "CHECK FAILED twinSeqFinite")
    yield ()
