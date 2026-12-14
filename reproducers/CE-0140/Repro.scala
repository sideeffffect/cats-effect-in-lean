//> using scala 3.3.7
//> using dep org.typelevel::cats-effect-testkit:3.7.1

// CE-0140: a finalizer that applies the `poll` of its own `uncancelable` region unmasks the fiber
// during finalization. The run loop then skips the rest of that finalizer and every remaining
// finalizer, and an outside `cancel` that took over the fiber never returns.
//
// IOFiber.scala at v3.7.1: `uncancelable` gives the poll id `masks + 1` (:562-563);
// `prepareFiberForCancelation` masks the fiber with `masks += 1` (:1145), so a finalizer that runs
// after `poll(...)` unmasked the fiber to 0 has `masks == 1 == id`, and the poll matches (:593-594).
// The fiber is canceled and unmasked again, so each next run-loop iteration calls
// `prepareFiberForCancelation(null)` (:242-244): it pops the next finalizer without running the
// current one (:1133-1149) and, with no finalizer left, ends the fiber with `Canceled` without the
// canceler's callback (`cb` is null) (:1150-1162).
// Scaladoc of `uncancelable` (MonadCancel.scala:259-262): "Polling in the wrong order" is a no-op;
// finalizers run uncancelable, inside the region of the poll.
//
// Scenarios (TestControl):
//   (A) guarantee: fa = uncancelable(poll => poll(canceled).onCancel(poll(unit) *> mark)); the
//       guarantee finalizer must run (fa started). Joined outcome and the marks are printed.
//   (B) bracket: acquire IO.pure(5), use = the fa of (A); the release must run.
//   (C) outside cancel: a fiber waits in poll(IO.never) with the poll-using finalizer; `cancel`
//       is started in its own fiber; after 10 s it must have returned.
//   (D) control: (A) with a finalizer that does not apply the poll: everything runs.
// The last line is REPRODUCED CE-0140 if (A) and (B) skip their finalizers, (C) is still pending,
// and (D) runs every finalizer.

package cats.effect.repro0140 {

import cats.effect.*
import cats.effect.testkit.TestControl
import scala.concurrent.duration.*

object Repro extends IOApp.Simple {
  val id = "CE-0140"

  def fa(log: Ref[IO, List[String]], usePoll: Boolean): IO[Unit] =
    IO.uncancelable { poll =>
      val inner = log.update("inner finalizer start" :: _) *>
        (if (usePoll) poll(log.update("inside poll" :: _)) else log.update("no poll" :: _)) *>
        log.update("inner finalizer end" :: _)
      poll(IO.canceled).onCancel(inner)
    }

  def scenarioAD(usePoll: Boolean): IO[(String, List[String])] = TestControl.executeEmbed {
    for {
      log <- Ref[IO].of(List.empty[String])
      f <- (log.update("fa started" :: _) *> fa(log, usePoll))
        .guarantee(log.update("guarantee finalizer" :: _)).start
      oc <- f.join
      l <- log.get
    } yield (oc.toString, l.reverse)
  }

  val scenarioB: IO[(String, List[String])] = TestControl.executeEmbed {
    for {
      log <- Ref[IO].of(List.empty[String])
      f <- IO.pure(5).bracket(_ => fa(log, usePoll = true))(_ => log.update("release" :: _)).start
      oc <- f.join
      l <- log.get
    } yield (oc.toString, l.reverse)
  }

  val scenarioC: IO[(String, List[String])] = TestControl.executeEmbed {
    for {
      log <- Ref[IO].of(List.empty[String])
      done <- Ref[IO].of(false)
      f <- IO.uncancelable { poll =>
        poll(IO.never[Unit]).onCancel(poll(log.update("inside poll" :: _)) *> log.update("finalizer end" :: _))
      }.onCancel(log.update("outer finalizer" :: _)).start
      _ <- IO.sleep(1.second)
      _ <- (f.cancel *> done.set(true)).start
      _ <- IO.sleep(10.seconds)
      d <- done.get
      l <- log.get
    } yield (if (d) "cancel returned" else "cancel pending after 10 s", l.reverse)
  }

  def run: IO[Unit] = for {
    a <- scenarioAD(usePoll = true)
    _ <- IO.println(s"(A) guarantee, poll in the inner finalizer: outcome=${a._1} log=${a._2}")
    b <- scenarioB
    _ <- IO.println(s"(B) bracket, poll in the inner finalizer: outcome=${b._1} log=${b._2}")
    c <- scenarioC
    _ <- IO.println(s"(C) outside cancel: ${c._1} log=${c._2}")
    d <- scenarioAD(usePoll = false)
    _ <- IO.println(s"(D) control, no poll: outcome=${d._1} log=${d._2}")
    okA = a._2.contains("fa started") && !a._2.contains("guarantee finalizer")
    okB = !b._2.contains("release")
    okC = c._1.startsWith("cancel pending")
    okD = d._2.contains("guarantee finalizer") && d._2.contains("inner finalizer end")
    _ <- IO.println(s"A=$okA B=$okB C=$okC D=$okD")
    _ <- IO.println(if (okA && okB && okC && okD) s"REPRODUCED $id" else s"NOT REPRODUCED $id")
  } yield ()
}

}
