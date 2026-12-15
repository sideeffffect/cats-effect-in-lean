//> using scala 3.3.7
//> using dep org.typelevel::cats-effect-testkit:3.7.1
import cats.effect.*
import cats.effect.testkit.TestControl
import cats.effect.unsafe.implicits.global
import cats.syntax.all.*
import scala.concurrent.duration.*
import java.util.concurrent.TimeoutException
import java.util.concurrent.atomic.AtomicInteger

object Probe {
  // Source is uncancelable: IO.uncancelable(_ => body). Scaladoc IO.scala:807 and
  // GenTemporal.scala:120: "If the source effect is uncancelable, a TimeoutException will never be raised."
  def prog(d: FiniteDuration, ran: AtomicInteger): IO[String] =
    IO.uncancelable(_ => IO(ran.incrementAndGet()).void).timeout(d).attempt.map {
      case Left(_: TimeoutException) => "timeout"
      case Left(e) => "err " + e
      case Right(_) => "ok"
    }

  def main(args: Array[String]): Unit = {
    // (1) TestControl, random task order per seed
    for (d <- List(0.millis, 1.milli)) {
      var to = 0; var noRun = 0
      for (seed <- 0 until 2000) {
        val ran = new AtomicInteger(0)
        val r = TestControl.executeEmbed(prog(d, ran), seed = Some(java.util.Base64.getEncoder.encodeToString((seed + 1000).toString.getBytes))).unsafeRunSync()
        if (r == "timeout") { to += 1; if (ran.get == 0) noRun += 1 }
      }
      println(s"TestControl d=$d: timeout $to of 2000, of them source never ran $noRun")
    }
    // (2) default runtime, idle
    for (d <- List(0.millis, 1.milli)) {
      val ran = new AtomicInteger(0)
      val rs = (1 to 20000).toList.traverse(_ => prog(d, ran)).unsafeRunSync()
      println(s"global idle d=$d: timeout ${rs.count(_ == "timeout")} of 20000; ran ${ran.get}")
    }
    // (3) default runtime under load: busy fibers that spin without yielding often
    for (d <- List(1.milli)) {
      val ran = new AtomicInteger(0)
      val busy = IO.blocking(()).void >> IO(Thread.sleep(0)).replicateA_(1).foreverM
      val load = (1 to 64).toList.parTraverse_(_ => IO.delay { var i = 0L; while (i < 20000000L) i += 1 }.replicateA_(20))
      val rs = (load.start, (1 to 2000).toList.parTraverse(_ => prog(d, ran))).flatMapN((f, rs) => f.cancel.as(rs)).unsafeRunSync()
      println(s"global loaded d=$d: timeout ${rs.count(_ == "timeout")} of 2000; ran ${ran.get}")
    }
  }
}
