//> using scala 3.3.7
//> using dep org.typelevel::cats-effect-testkit:3.7.1

// CE-0143: `timeout` / `timeoutTo` of an uncancelable source raise the TimeoutException
// (evaluate the fallback) when the source fiber is canceled before it first runs.
//
// Scaladoc at v3.7.1: IO.scala:807 "If the source effect is uncancelable, a `TimeoutException`
// will never be raised." IO.scala:843 "If the source in uncancelable, `fallback` will never be
// evaluated." (Same sentences in GenTemporal.scala:85 and :120.)
//
// IO#timeoutTo (IO.scala:850-860) races the source against IO.sleep(d) with racePair. With
// d = 0, IO.sleep(0) is IO.cede (IOFiber.scala:959, :979). If the sleep fiber is scheduled
// before the source fiber, the timer side wins, and `f.cancel` hits a source fiber that has not
// run yet: execR (IOFiber.scala:1386-1389) completes it Canceled without running the source, so
// `IO.uncancelable(...)` never starts, `f.join` gives Canceled, and the fallback runs.
//
// Scenarios (TestControl, 200 seeds each; the seed sets the task order):
//   (A) IO.uncancelable(_ => IO(ran = true)).timeout(0.millis): TimeoutException and ran = false
//   (B) IO.uncancelable(_ => IO(ran = true)).timeoutTo(0.millis, IO(fallback = true))
//   (C) control: as (A) with 1 millisecond: never a TimeoutException
// The last line is REPRODUCED CE-0143 if (A) > 0, (B) > 0 and (C) = 0.

package cats.effect.repro0143 {

import cats.effect.*
import cats.effect.testkit.TestControl
import cats.effect.unsafe.implicits.global
import scala.concurrent.duration.*
import java.util.concurrent.TimeoutException
import java.util.concurrent.atomic.AtomicBoolean

object Repro {
  def seed(i: Int): Option[String] =
    Some(java.util.Base64.getEncoder.encodeToString((i + 1000).toString.getBytes))

  // returns (timeout raised, source ran)
  def runTimeout(d: FiniteDuration, i: Int): (Boolean, Boolean) = {
    val ran = new AtomicBoolean(false)
    val prog = IO.uncancelable(_ => IO(ran.set(true))).timeout(d).attempt.map {
      case Left(_: TimeoutException) => true
      case _ => false
    }
    val to = TestControl.executeEmbed(prog, seed = seed(i)).unsafeRunSync()
    (to, ran.get)
  }

  // returns (fallback evaluated, source ran)
  def runTimeoutTo(d: FiniteDuration, i: Int): (Boolean, Boolean) = {
    val ran = new AtomicBoolean(false)
    val fb = new AtomicBoolean(false)
    val prog = IO.uncancelable(_ => IO(ran.set(true))).timeoutTo(d, IO(fb.set(true)))
    TestControl.executeEmbed(prog, seed = seed(i)).unsafeRunSync()
    (fb.get, ran.get)
  }

  def main(args: Array[String]): Unit = {
    val n = 200
    val a = (0 until n).map(runTimeout(0.millis, _))
    val b = (0 until n).map(runTimeoutTo(0.millis, _))
    val c = (0 until n).map(runTimeout(1.milli, _))
    val aHit = a.count(_ == (true, false))
    val bHit = b.count(_ == (true, false))
    val cHit = c.count(_._1)
    println(s"(A) timeout(0) of uncancelable source: TimeoutException in ${a.count(_._1)} of $n seeds; source never ran in $aHit of them")
    println(s"(B) timeoutTo(0) of uncancelable source: fallback evaluated in ${b.count(_._1)} of $n seeds; source never ran in $bHit of them")
    println(s"(C) control timeout(1 ms): TimeoutException in $cHit of $n seeds")
    if (aHit > 0 && bHit > 0 && cHit == 0) println("REPRODUCED CE-0143")
    else println("NOT REPRODUCED CE-0143")
  }
}
}
