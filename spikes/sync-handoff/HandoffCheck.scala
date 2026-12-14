//> using scala 3.3.7
//> using dep org.typelevel::cats-effect:3.7.1
//> using dep org.typelevel::cats-effect-testkit:3.7.1

// Phase 8 batch 8.2, track P: real-library check of the proven statement
// `std.Queue.Synchronous.tryHandoff` (Props/Phase7/Queue.lean `syncHandoff`,
// Proofs/Phase8/SyncHandoff.lean `syncHandoff_proven`).
//
// Same programs as the model harness: the root starts fiber 0, then fiber 1, then joins both.
//   A: fiber 0 `q.offer(x)`, fiber 1 `q.tryTake`  -> tryTake = Some(x), both joins Succeeded.
//   B: fiber 0 `q.take`,     fiber 1 `q.tryOffer(x)` -> tryOffer = true, take = x, both Succeeded.
// Schedule: a FIFO executor (always run the oldest ready task), as in the difftest replay
// mode with no choices (difftest Runner.replay, pick 0) = the schedule `[]` of the statement:
// the waiting partner suspends before the try* fiber starts.
// Note: TestControl.executeEmbed without a seed is NOT FIFO (TestContext uses a random seed).
// Elements: many values of different types (the statement quantifies over every `Val`).
// Extra (not in the statement, the model has no null): x = null.
// Also informational: random TestControl seeds (the statement does not cover them).
//
// Last line: `CHECK OK syncHandoff` when every FIFO run meets the statement.

import cats.effect.*
import cats.effect.std.Queue
import cats.effect.testkit.TestControl
import cats.syntax.all.*
import cats.effect.unsafe.{IORuntime, IORuntimeConfig, Scheduler}
import scala.collection.mutable
import scala.concurrent.ExecutionContext
import scala.concurrent.duration.FiniteDuration

object HandoffCheck extends IOApp.Simple:

  /** Run `io` on a one-thread FIFO executor (pick 0 at each step). `None`: blocked or out of steps. */
  def fifo[A](io: IO[A], maxSteps: Int = 100000): Option[Either[Throwable, A]] =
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

  /** Variant of A for random schedules: if tryTake ran first, take the element so fiber 0 ends. */
  def progARobust(x: Any): IO[Boolean] =
    for
      q <- Queue.synchronous[IO, Any]
      f0 <- q.offer(x).start
      f1 <- q.tryTake.start
      r <- f1.joinWithNever
      _ <- if r.isEmpty then q.take.void else IO.unit
      _ <- f0.joinWithNever
    yield r == Some(x)

  def progA(x: Any): IO[(Outcome[IO, Throwable, Unit], Outcome[IO, Throwable, Option[Any]], Option[Option[Any]])] =
    for
      q <- Queue.synchronous[IO, Any]
      f0 <- q.offer(x).start
      f1 <- q.tryTake.start
      o0 <- f0.join
      o1 <- f1.join
      r <- o1 match
        case Outcome.Succeeded(fa) => fa.map(Some(_))
        case _ => IO.pure(None)
    yield (o0, o1, r)

  def progB(x: Any): IO[(Outcome[IO, Throwable, Any], Outcome[IO, Throwable, Boolean], Option[Any], Option[Boolean])] =
    for
      q <- Queue.synchronous[IO, Any]
      f0 <- q.take.start
      f1 <- q.tryOffer(x).start
      o1 <- f1.join
      // if tryOffer failed, the taker would wait forever: give it the element to end the run
      b <- o1 match
        case Outcome.Succeeded(fa) => fa
        case _ => IO.pure(false)
      _ <- if b then IO.unit else q.offer(x)
      o0 <- f0.join
      t <- o0 match
        case Outcome.Succeeded(fa) => fa.map(Some(_))
        case _ => IO.pure(None)
    yield (o0, o1, t, Some(b))

  val elems: List[Any] = List(0, 1, -1, 42, Int.MaxValue, Int.MinValue, Long.MaxValue, "", "x", "hello",
    true, false, (), Some(1), None, List(1, 2, 3), Nil, (1, "a"), Left(3), Right("r"), 3.14, 'c',
    new Object, Vector.empty, Map(1 -> 2)) ++ List.tabulate(200)(i => i * 7919 - 5000)

  def okA(x: Any)(r: (Outcome[IO, Throwable, Unit], Outcome[IO, Throwable, Option[Any]], Option[Option[Any]])): Boolean =
    r._1.isSuccess && r._2.isSuccess && r._3 == Some(Some(x))

  def okB(x: Any)(r: (Outcome[IO, Throwable, Any], Outcome[IO, Throwable, Boolean], Option[Any], Option[Boolean])): Boolean =
    r._1.isSuccess && r._2.isSuccess && r._3 == Some(x) && r._4 == Some(true)

  def run: IO[Unit] =
    IO.unit.flatMap { _ =>
      val fifoA = elems.map(x => fifo(progA(x)).exists(_.exists(okA(x))))
      val fifoB = elems.map(x => fifo(progB(x)).exists(_.exists(okB(x))))
      val nullA = fifo(progA(null)).exists(_.exists(okA(null)))
      val nullB = fifo(progB(null)).exists(_.exists(okB(null)))
      check(fifoA, fifoB, nullA, nullB)
    }

  def check(fifoA: List[Boolean], fifoB: List[Boolean], nullA: Boolean, nullB: Boolean): IO[Unit] =
    val seeds = (1 to 2000).toList
    for
      rndA <- seeds.traverse { s =>
        val x = s * 31
        TestControl.executeEmbed(progARobust(x), seed = Some(java.util.Base64.getEncoder.encodeToString(s.toString.getBytes)))
      }
      rndB <- seeds.traverse { s =>
        val x = s * 31
        TestControl.executeEmbed(progB(x), seed = Some(java.util.Base64.getEncoder.encodeToString(s.toString.getBytes))).map(okB(x))
      }
      _ <- IO.println(s"FIFO A: ${fifoA.count(identity)}/${fifoA.size} meet the statement")
      _ <- IO.println(s"FIFO B: ${fifoB.count(identity)}/${fifoB.size} meet the statement")
      _ <- IO.println(s"extra x = null: A ${nullA}, B ${nullB}")
      _ <- IO.println(s"random seeds (not covered by the statement): A ${rndA.count(identity)}/${rndA.size}, B ${rndB.count(identity)}/${rndB.size} hand over")
      _ <- IO.println(if fifoA.forall(identity) && fifoB.forall(identity) then "CHECK OK syncHandoff" else "CHECK FAILED syncHandoff")
    yield ()
