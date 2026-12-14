//> using scala 3.3.7
//> using dep org.typelevel::cats-effect-testkit:3.7.1

// CE-0141: an unhandled failure of the `racePair` loser is never reported, while the same
// failure of an unjoined `start` fiber is reported to `ExecutionContext#reportFailure`.
//
// IOFiber.scala at v3.7.1: `done(oc)` (:1092-1126) reports an `Errored` outcome when no callback
// receives it and `runtime.config.reportUnhandledFiberErrors` is on (:1099-1103, default on).
// `start` (:890-906) makes a fiber with no callback. `racePair` (:908-950) gives both fibers a
// callback (`setCallback`, :934-935) that only feeds the race. After the winner completes, the
// loser is a `Fiber` that the caller holds, exactly as after `start`, but its callback still
// counts as a receiver, so its failure is never reported, also when nobody joins it.
//
// Scenarios (one runtime each; compute pool = global EC with a recording `reportFailure`):
//   (A) start(sleep(10 ms) *> raise(Boom)) *> sleep(500 ms): the fiber is never joined.
//   (B) racePair(unit, sleep(10 ms) *> raise(Boom)) *> sleep(500 ms): the loser is never joined.
// Each loser records its own outcome (guaranteeCase) so we see that it failed with Boom.
// The last line is REPRODUCED CE-0141 if (A) reports Boom and (B) reports nothing, although
// the loser of (B) ended Errored(Boom).

package cats.effect.repro0141 {

import cats.effect.*
import cats.effect.unsafe.*
import scala.concurrent.ExecutionContext
import scala.concurrent.duration.*

object Repro {
  val id = "CE-0141"
  case object Boom extends RuntimeException("boom")

  /** Runs `prog` on a fresh runtime; returns the reported failures and the loser outcome. */
  def withRuntime(prog: Ref[IO, String] => IO[Unit]): (List[String], String) = {
    @volatile var reported: List[Throwable] = Nil
    val base = ExecutionContext.global
    val ec = new ExecutionContext {
      def execute(r: Runnable): Unit = base.execute(r)
      def reportFailure(t: Throwable): Unit = synchronized { reported ::= t }
    }
    val (sched, sdSched) = IORuntime.createDefaultScheduler()
    val (blocking, sdBlocking) = IORuntime.createDefaultBlockingExecutionContext()
    val rt = IORuntime
      .builder()
      .setCompute(ec, () => ())
      .setBlocking(blocking, sdBlocking)
      .setScheduler(sched, sdSched)
      .build()
    val loserOc = (for {
      r <- Ref.of[IO, String]("not done")
      _ <- prog(r)
      s <- r.get
    } yield s).unsafeRunSync()(rt)
    rt.shutdown()
    (reported.map(_.getMessage), loserOc)
  }

  def loser(r: Ref[IO, String]): IO[Unit] =
    (IO.sleep(10.millis) *> IO.raiseError[Unit](Boom)).guaranteeCase(oc => r.set(oc.toString))

  def main(args: Array[String]): Unit = {
    val (repA, ocA) = withRuntime(r => loser(r).start *> IO.sleep(500.millis))
    println(s"(A) start, never joined:         reported=$repA loser=$ocA")
    val (repB, ocB) = withRuntime(r => IO.racePair(IO.unit, loser(r)).void *> IO.sleep(500.millis))
    println(s"(B) racePair loser, never joined: reported=$repB loser=$ocB")
    val okA = repA == List("boom") && ocA.startsWith("Errored")
    val okB = repB.isEmpty && ocB.startsWith("Errored")
    println(s"A=$okA B=$okB")
    println(if (okA && okB) s"REPRODUCED $id" else s"NOT REPRODUCED $id")
  }
}

}
