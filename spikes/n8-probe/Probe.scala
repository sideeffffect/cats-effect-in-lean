//> using scala 3.3.7
//> using dep org.typelevel::cats-effect:3.7.1

// Track N8 (Phase 8 batch 8.13) probe on the real library. Default runtime.
//   V*: Dispatcher#unsafeToFutureCancelable result Future holds the effect's result (no cancel).
//   G*: IO#guaranteeCase and the kernel default: a finalizer function that throws vs one that
//       raises, for Errored (review batch 32, N4).
//   Q*: Dequeue.bounded(0) and PQueue.bounded(0) vs Queue.bounded(0) (= synchronous): tryTake
//       while an offerer waits; a polling consumer.

import cats.effect.*
import cats.effect.kernel.{MonadCancel, Outcome}
import cats.effect.std.{Dispatcher, Dequeue, PQueue, Queue}
import cats.effect.unsafe.implicits.global
import cats.syntax.all.*
import scala.concurrent.{Await, Future}
import scala.concurrent.duration.*
import scala.util.Try

object Probe {
  final case class E(n: Int) extends RuntimeException(s"E$n")

  def state[A](f: Future[A]): String =
    try Await.result(f, 2.seconds).toString
    catch {
      case _: java.util.concurrent.TimeoutException => "PENDING"
      case t: Throwable => s"Failure($t)"
    }

  // V: random effects, no cancel; compare each Future with the effect's own outcome
  def vRun(par: Boolean, n: Int): (Int, Int) = {
    val rnd = new scala.util.Random(42 + (if (par) 1 else 0))
    var ok = 0
    var bad = 0
    val res = (if (par) Dispatcher.parallel[IO](await = true) else Dispatcher.sequential[IO](await = true))
      .use { d =>
        IO.blocking {
          (0 until n).map { i =>
            val k = rnd.nextInt(5)
            val fa: IO[Int] = k match {
              case 0 => IO.pure(i)
              case 1 => IO.raiseError(E(i))
              case 2 => IO.sleep(1.milli).as(i)
              case 3 => IO.cede *> IO.raiseError(E(i))
              case _ => IO.defer(IO.pure(i * 2))
            }
            val expected = k match {
              case 1 | 3 => s"Failure(${E(i)})"
              case 4 => (i * 2).toString
              case _ => i.toString
            }
            (d.unsafeToFutureCancelable(fa)._1, expected)
          }.toList
            // read every Future inside the scope (CE-0091: parallel(await = true) can drop an
            // effect that is not started when the scope closes)
            .map { case (f, exp) => (state(f), exp) }
        }
      }
      .unsafeRunSync()
    res.foreach { case (got, exp) => if (got == exp) ok += 1 else { bad += 1; if (bad <= 3) println(s"  got $got, expected $exp") } }
    (ok, bad)
  }

  def outcome[A](io: IO[A]): String = {
    val reported = new java.util.concurrent.ConcurrentLinkedQueue[String]()
    val ec = new scala.concurrent.ExecutionContext {
      def execute(r: Runnable): Unit = global.compute.execute(r)
      def reportFailure(t: Throwable): Unit = reported.add(t.getMessage)
    }
    val r = Try(io.evalOn(ec).attempt.unsafeRunSync()).fold(t => s"thrown $t", _.toString)
    s"$r, reported = ${reported.toArray.mkString("[", ", ", "]")}"
  }

  def main(args: Array[String]): Unit = {
    for (par <- List(false, true)) {
      val (ok, bad) = vRun(par, 2000)
      println(s"(V) ${if (par) "parallel" else "sequential"}(await = true), 2000 effects: Future = outcome $ok, differs $bad")
    }

    // G: finalizer for Errored throws E2 vs raises E2; source raises E1
    val thr: Outcome[IO, Throwable, Int] => IO[Unit] = {
      case Outcome.Errored(_) => throw E(2)
      case _ => IO.unit
    }
    val rai: Outcome[IO, Throwable, Int] => IO[Unit] = {
      case Outcome.Errored(_) => IO.raiseError(E(2))
      case _ => IO.unit
    }
    println(s"(G1) IO#guaranteeCase, finalizer throws E2: ${outcome(IO.raiseError[Int](E(1)).guaranteeCase(thr))}")
    println(s"(G2) IO#guaranteeCase, finalizer raises E2: ${outcome(IO.raiseError[Int](E(1)).guaranteeCase(rai))}")
    // kernel default MonadCancel#guaranteeCase (MonadCancel.scala:365-372) on IO's operations
    val kernel = new MonadCancel[IO, Throwable] {
      private val I = IO.asyncForIO
      def pure[A](a: A) = I.pure(a)
      def raiseError[A](e: Throwable) = I.raiseError(e)
      def handleErrorWith[A](fa: IO[A])(f: Throwable => IO[A]) = I.handleErrorWith(fa)(f)
      def flatMap[A, B](fa: IO[A])(f: A => IO[B]) = I.flatMap(fa)(f)
      def tailRecM[A, B](a: A)(f: A => IO[Either[A, B]]) = I.tailRecM(a)(f)
      def forceR[A, B](fa: IO[A])(fb: IO[B]) = I.forceR(fa)(fb)
      def uncancelable[A](body: Poll[IO] => IO[A]) = I.uncancelable(body)
      def canceled = I.canceled
      def onCancel[A](fa: IO[A], fin: IO[Unit]) = I.onCancel(fa, fin)
      def rootCancelScope = I.rootCancelScope
    }
    println(s"(G3) kernel default guaranteeCase, finalizer throws E2: ${outcome(kernel.guaranteeCase(IO.raiseError[Int](E(1)))(thr))}")
    println(s"(G4) kernel default guaranteeCase, finalizer raises E2: ${outcome(kernel.guaranteeCase(IO.raiseError[Int](E(1)))(rai))}")
    val thrB: (Unit, Outcome[IO, Throwable, Int]) => IO[Unit] = (_, oc) => thr(oc)
    val raiB: (Unit, Outcome[IO, Throwable, Int]) => IO[Unit] = (_, oc) => rai(oc)
    println(s"(G5) IO.unit.bracketCase, release throws E2: ${outcome(IO.unit.bracketCase(_ => IO.raiseError[Int](E(1)))(thrB))}")
    println(s"(G6) IO.unit.bracketCase, release raises E2: ${outcome(IO.unit.bracketCase(_ => IO.raiseError[Int](E(1)))(raiB))}")
    val onErrT: Throwable => IO[Unit] = _ => throw E(2)
    val onErrR: Throwable => IO[Unit] = _ => IO.raiseError(E(2))
    println(s"(G7) IO#onError(pf), pf throws E2: ${outcome(IO.raiseError[Int](E(1)).onError { case t => onErrT(t) })}")
    println(s"(G8) IO#onError(pf), pf raises E2: ${outcome(IO.raiseError[Int](E(1)).onError { case t => onErrR(t) })}")

    // Q: capacity 0. An offerer waits (offer(1) in a fiber); after 100 ms the root calls tryTake,
    // then polls tryTake 50 times with 2 ms sleeps; then size; then take with a 1 s timeout.
    def q0(name: String, mk: IO[(Int => IO[Unit], IO[Option[Int]], IO[Int], IO[Int])]): Unit = {
      val r = mk.flatMap { case (offer, tryTake, size, take) =>
        for {
          f <- offer(1).start
          _ <- IO.sleep(100.millis)
          t1 <- tryTake
          polled <- (IO.sleep(2.millis) *> tryTake).iterateUntil(_.isDefined).timeout(100.millis).attempt
          sz <- size
          tk <- take.timeout(1.second).attempt
          fo <- f.join.timeout(1.second).attempt
        } yield s"tryTake = $t1, polling 100 ms = ${polled.fold(_ => "none", _.toString)}, size = $sz, take = ${tk.fold(_ => "timeout", _.toString)}, offerer = ${fo.fold(_ => "blocked", _.toString)}"
      }
      println(s"(Q) $name: ${r.unsafeRunSync()}")
    }
    q0("Queue.bounded(0)", Queue.bounded[IO, Int](0).map(q => (q.offer, q.tryTake, q.size, q.take)))
    q0("Queue.synchronous", Queue.synchronous[IO, Int].map(q => (q.offer, q.tryTake, q.size, q.take)))
    q0("Dequeue.bounded(0)", Dequeue.bounded[IO, Int](0).map(q => (q.offer, q.tryTake, q.size, q.take)))
    q0("PQueue.bounded(0)", PQueue.bounded[IO, Int](0).map(q => (q.offer, q.tryTake, q.size, q.take)))

    // Q2: size above the capacity: two takers wait, then two offers; size read at once
    def q2(name: String, mk: IO[(Int => IO[Unit], IO[Int], IO[Int])]): Unit = {
      val r = mk.flatMap { case (offer, size, take) =>
        for {
          t1 <- take.start
          t2 <- take.start
          _ <- IO.sleep(50.millis)
          s <- IO.uncancelable(_ => offer(1) *> offer(2) *> size)
          a <- t1.joinWithNever
          b <- t2.joinWithNever
        } yield s"size right after the two offers = $s, taken = ${List(a, b).sorted}"
      }
      println(s"(Q2) $name: ${r.unsafeRunSync()}")
    }
    q2("Queue.bounded(1)", Queue.bounded[IO, Int](1).map(q => (q.offer, q.size, q.take)))
    q2("Queue.bounded(0)", Queue.bounded[IO, Int](0).map(q => (q.offer, q.size, q.take)))
    q2("Dequeue.bounded(1)", Dequeue.bounded[IO, Int](1).map(q => (q.offer, q.size, q.take)))
    q2("Dequeue.bounded(0)", Dequeue.bounded[IO, Int](0).map(q => (q.offer, q.size, q.take)))
    q2("PQueue.bounded(0)", PQueue.bounded[IO, Int](0).map(q => (q.offer, q.size, q.take)))
    System.exit(0)
  }
}
