//> using scala 3.3.7
//> using dep org.typelevel::cats-effect:3.7.1

// Track N11, eleventh search round: smoke probe on the real library (not a reproducer).
// S1-S2: QueueSuite tests that the maintainers run only on some twins, run on the other twins.
// T1-T4: throw-vs-raise twins of CE-0160 in other combinators.
import cats.effect.*
import cats.effect.std.*
import cats.effect.kernel.Outcome
import cats.syntax.all.*
import cats.effect.unsafe.implicits.global
import scala.concurrent.ExecutionContext
import scala.concurrent.duration.*
import scala.util.Try

object Probe {
  final class E(m: String) extends RuntimeException(m) { override def toString = s"E($m)" }
  def p(n: String, v: Any) = println(s"$n: $v")

  // the QueueSuite "not lose data on canceled take" test (QueueSuite.scala:793-850), one round
  def lostOnCanceledTake(mk: IO[(Int => IO[Unit], IO[Int])]): IO[Option[Boolean]] = for {
    q <- mk
    (offer, take) = q
    _ <- 0.until(100).toList.traverse_(offer(_) *> IO.cede).start
    results <- IO.ref(-1)
    latch <- IO.deferred[Unit]
    consumer = latch.complete(()) *> IO.uncancelable(_(take).flatMap(results.set(_))).replicateA_(100)
    f <- consumer.start
    _ <- latch.get
    _ <- f.cancel
    max <- results.get
    r <-
      if (max < 99) take.timeout(2.seconds).attempt.map {
        case Right(next) => Some(next != max + 1)
        case Left(_) => Some(true)
      }
      else IO.pure(None)
  } yield r

  // the QueueSuite "ensure takers are awakened under all circumstances" test (:853-892), one round
  def takerLost(mk: IO[(Int => IO[Unit], IO[Int])]): IO[Boolean] = for {
    q <- mk
    (offer, take) = q
    takenR <- IO.deferred[Option[Int]]
    taker1 = take.guaranteeCase {
      case Outcome.Succeeded(ioa) => ioa.flatMap(t => takenR.complete(Some(t))).void
      case _ => takenR.complete(None).void
    }
    t1 <- taker1.start
    t2 <- take.start
    _ <- IO.sleep(20.millis)
    _ <- IO.both(offer(42), t1.cancel)
    taken <- takenR.get
    lost <- taken match {
      case Some(_) => t2.cancel.as(false)
      case None => t2.join.timeout(2.seconds).attempt.map(_.isLeft)
    }
  } yield lost

  // synchronous queue - not lose offer when taker is canceled during exchange (:85-113), one round
  def offerLost(mk: IO[(Unit => IO[Unit], IO[Unit])]): IO[Boolean] = for {
    q <- mk
    (offer, take) = q
    latch <- CountDownLatch[IO](2)
    offererDone <- IO.ref(false)
    _ <- (latch.release *> latch.await *> offer(())).guarantee(offererDone.set(true)).start
    taker <- (latch.release *> latch.await *> take).start
    _ <- latch.await
    _ <- taker.cancel
    oc <- taker.join
    lost <-
      if (oc.isCanceled) offererDone.get.flatMap { b =>
        if (b) take.timeout(1.second).attempt.map(_.isLeft) else IO.pure(false)
      }
      else IO.pure(false)
  } yield lost

  def counts[A](n: Int, io: IO[A]): Map[A, Int] =
    List.fill(n)(io).sequence.unsafeRunSync().groupBy(identity).view.mapValues(_.size).toMap

  def withReports[A](io: IO[A]): (Either[Throwable, A], List[String]) = {
    val reported = scala.collection.mutable.ListBuffer.empty[String]
    val ec = new ExecutionContext {
      def execute(r: Runnable) = r.run()
      def reportFailure(t: Throwable) = reported += t.getMessage
    }
    val r = io.attempt.evalOn(ec).unsafeRunSync()
    (r, reported.toList)
  }

  def main(args: Array[String]): Unit = {
    val dq: IO[(Int => IO[Unit], IO[Int])] = Dequeue.unbounded[IO, Int].map(q => (q.offer, q.take))
    val dqb: IO[(Int => IO[Unit], IO[Int])] = Dequeue.bounded[IO, Int](100).map(q => (q.offer, q.take))
    val pq: IO[(Int => IO[Unit], IO[Int])] = PQueue.unbounded[IO, Int].map(q => (q.offer, q.take))
    val pqb: IO[(Int => IO[Unit], IO[Int])] = PQueue.bounded[IO, Int](100).map(q => (q.offer, q.take))
    val qu: IO[(Int => IO[Unit], IO[Int])] = Queue.unbounded[IO, Int].map(q => (q.offer, q.take))
    val dqBack: IO[(Int => IO[Unit], IO[Int])] = Dequeue.unbounded[IO, Int].map(q => (q.offerFront, q.takeBack))

    // S1: cancelableTakeTests on the unbounded Dequeue and PQueue (not run upstream)
    for ((n, mk) <- List("Queue.unbounded" -> qu, "Dequeue.unbounded" -> dq, "Dequeue.unbounded front/back" -> dqBack,
        "PQueue.unbounded" -> pq, "Dequeue.bounded(100)" -> dqb, "PQueue.bounded(100)" -> pqb)) {
      p(s"S1a $n lost-on-canceled-take", counts(200, lostOnCanceledTake(mk)))
      p(s"S1b $n taker-lost", counts(200, takerLost(mk)))
    }

    // S2: synchronous-queue tests on the zero-capacity twins
    val sq: IO[(Unit => IO[Unit], IO[Unit])] = Queue.synchronous[IO, Unit].map(q => (q.offer, q.take))
    val dq0: IO[(Unit => IO[Unit], IO[Unit])] = Dequeue.bounded[IO, Unit](0).map(q => (q.offer, q.take))
    val pq0: IO[(Unit => IO[Unit], IO[Unit])] = PQueue.bounded[IO, Unit](0).map(q => (q.offer, q.take))
    for ((n, mk) <- List("Queue.synchronous" -> sq, "Dequeue.bounded(0)" -> dq0, "PQueue.bounded(0)" -> pq0))
      p(s"S2 $n offer-lost", Try(counts(300, offerLost(mk))))

    // T1: Resource.make release throws vs raises when use fails (CE-0160 path through Resource#use)
    val e1 = new E("E1")
    p("T1a Resource.make, release throws E2", withReports(Resource.make(IO.unit)(_ => throw new E("E2")).use(_ => IO.raiseError[Int](e1))))
    p("T1b Resource.make, release raises E2", withReports(Resource.make(IO.unit)(_ => IO.raiseError(new E("E2"))).use(_ => IO.raiseError[Int](e1))))
    // T2: Resource.onFinalizeCase
    p("T2a onFinalizeCase throws E2", withReports(Resource.unit[IO].onFinalizeCase(_ => throw new E("E2")).use(_ => IO.raiseError[Int](e1))))
    p("T2b onFinalizeCase raises E2", withReports(Resource.unit[IO].onFinalizeCase(_ => IO.raiseError(new E("E2"))).use(_ => IO.raiseError[Int](e1))))
    // T3: IO#onError throws vs raises (ApplicativeError.onError: the callback error wins in both)
    p("T3a onError throws E2", withReports(IO.raiseError[Int](e1).onError { case _ => throw new E("E2") }))
    p("T3b onError raises E2", withReports(IO.raiseError[Int](e1).onError { case _ => IO.raiseError(new E("E2")) }))
    // T4: Resource#use with allocated release (Resource.allocated then the release)
    p("T4a allocatedCase release throws E2 for Errored", withReports(
      Resource.makeCase(IO.unit) { case (_, Resource.ExitCase.Errored(_)) => throw new E("E2"); case _ => IO.unit }
        .use(_ => IO.raiseError[Int](e1))))
    // T5: Supervisor/background: background fiber function? (none); Dispatcher: none.
  }
}
