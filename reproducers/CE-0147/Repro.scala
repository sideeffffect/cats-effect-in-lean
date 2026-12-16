//> using scala 3.3.7
//> using dep org.typelevel::cats-effect:3.7.1

// CE-0147: `Dispatcher#unsafeToFutureCancelable` never completes the result `Future` of an effect
// that is canceled with the returned cancel action. A caller that waits for the `Future` hangs.
// The twin `IO#unsafeToFutureCancelable` fails its `Future` with `CancellationException`.
//
// `Dispatcher.impl` (std/shared/src/main/scala/cats/effect/std/Dispatcher.scala, v3.7.1):
//
//   val promisory = MonadCancel[F] uncancelable { poll =>                      // :300
//     ...
//     poll(fe.guarantee(completeState))                                         // :316
//       .redeemWith(e => Sync[F].delay(result.failure(e)),                     // :317-319
//                   a => Sync[F].delay(result.success(a)))
//       .void
//   }
//
// `result` is completed only in `redeemWith`. The cancel action of a running effect cancels the
// fiber of `promisory` inside `poll` (`:351-356`, `:425-430`, `:618-619`), so `redeemWith` never
// runs. A cancel before the worker starts the effect (`:343-349`) makes the worker skip it
// (`:453-454`). In both cases `result` stays empty.
//
// IO#unsafeToFutureCancelable (core/shared/src/main/scala/cats/effect/IO.scala:1092-1102):
//   unsafeRunFiber(p.failure(new CancellationException("The fiber was canceled")), p.failure, p.success)
//
// Scenarios (default runtime; "PENDING" = the Future is not completed 2 s after the cancel
// returned):
//   (A) Dispatcher.parallel(await = false): IO.never, started, canceled          -> PENDING
//   (B) Dispatcher.parallel(await = true):  IO.sleep(200 ms).as(1), started, canceled, then wait
//       past the end of the sleep                                                -> PENDING
//   (C) Dispatcher.parallel: the effect cancels itself (IO.canceled), no cancel  -> PENDING
//       (the self-cancel part is known upstream: issue #2448, open)
//   (D) Dispatcher.sequential(await = true): a first effect (IO.sleep(300 ms)) holds the only
//       worker; a second effect is submitted and canceled before it starts (RegState.Unstarted,
//       `:343-349`); the worker later takes it, completes the cancel latch and skips it
//       (`:453-454`): the cancel Future completes, the result Future stays PENDING, the effect
//       never ran (track N8, review batch 32 N2)
//   (T) twin IO#unsafeToFutureCancelable: IO.never, started, canceled           -> Failure(CancellationException)
// REPRODUCED if (A), (B) and (D) stay pending after the cancel completed and (T) fails.

import cats.effect.*
import cats.effect.std.Dispatcher
import cats.effect.unsafe.implicits.global
import scala.concurrent.{Await, Future}
import scala.concurrent.duration.*
import java.util.concurrent.CountDownLatch

object Repro {
  def state[A](f: Future[A]): String =
    try Await.result(f, 2.seconds).toString
    catch {
      case _: java.util.concurrent.TimeoutException => "PENDING"
      case t: Throwable => s"Failure(${t.getClass.getSimpleName})"
    }

  /** Submit `fa` (it counts down `started` first), wait until it started, call the cancel action
    * and wait for its Future; then report the result Future. */
  def canceled[A](d: Dispatcher[IO], fa: IO[A], extraWait: Long): (String, String) = {
    val started = new CountDownLatch(1)
    val (fut, cancel) = d.unsafeToFutureCancelable(IO(started.countDown()) *> fa)
    started.await()
    val c = state(cancel())
    Thread.sleep(extraWait)
    (c, state(fut))
  }

  def main(args: Array[String]): Unit = {
    val a = Dispatcher.parallel[IO](await = false)
      .use(d => IO.blocking(canceled(d, IO.never[Int], 0)))
      .unsafeRunSync()
    println(s"(A) parallel(await = false), never, canceled: cancel = ${a._1}, result = ${a._2}")

    val b = Dispatcher.parallel[IO](await = true)
      .use(d => IO.blocking(canceled(d, IO.sleep(200.millis).as(1), 500)))
      .unsafeRunSync()
    println(s"(B) parallel(await = true), sleep 200 ms, canceled: cancel = ${b._1}, result = ${b._2}")

    val c = Dispatcher.parallel[IO](await = false)
      .use(d => IO.blocking(state(d.unsafeToFuture(IO.canceled.as(1)))))
      .unsafeRunSync()
    println(s"(C) parallel, the effect cancels itself: result = $c")

    val d = Dispatcher.sequential[IO](await = true)
      .use { disp =>
        IO.blocking {
          val ran = new java.util.concurrent.atomic.AtomicBoolean(false)
          val firstStarted = new CountDownLatch(1)
          val (f1, _) = disp.unsafeToFutureCancelable(IO(firstStarted.countDown()) *> IO.sleep(300.millis).as(1))
          firstStarted.await()
          val (f2, cancel2) = disp.unsafeToFutureCancelable(IO(ran.set(true)).as(2))
          val c2 = state(cancel2())
          (state(f1), c2, state(f2), ran.get())
        }
      }
      .unsafeRunSync()
    println(s"(D) sequential(await = true), canceled before start: first = ${d._1}, cancel = ${d._2}, result = ${d._3}, ran = ${d._4}")

    val t = {
      val started = new CountDownLatch(1)
      val (fut, cancel) = (IO(started.countDown()) *> IO.never[Int]).unsafeToFutureCancelable()
      started.await()
      val cs = state(cancel())
      (cs, state(fut))
    }
    println(s"(T) twin IO#unsafeToFutureCancelable, never, canceled: cancel = ${t._1}, result = ${t._2}")

    val ok = a == ("()", "PENDING") && b == ("()", "PENDING") &&
      d == ("1", "()", "PENDING", false) &&
      t == ("()", "Failure(CancellationException)")
    println(if (ok) "REPRODUCED CE-0147" else "NOT REPRODUCED CE-0147")
    System.exit(0)
  }
}
