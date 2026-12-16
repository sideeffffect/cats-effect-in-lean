//> using scala 3.3.7
//> using dep org.typelevel::cats-effect:3.7.1

// Track N11, eleventh search round, third probe (not a reproducer).
// S3: Supervisor#supervise that races with the release of the Supervisor (Scaladoc: "The fibers
// started via the supervisor are guaranteed to be terminated when the supervisor is terminated";
// "Trying to start an effect ... on an already finalized supervisor results in an error").
// A leak: the supervised effect runs its body after the release of the Supervisor completed.
import cats.effect.*
import cats.effect.std.*
import cats.syntax.all.*
import cats.effect.unsafe.implicits.global
import scala.concurrent.duration.*

object Probe3 {
  def round(await: Boolean, k: Int, j: Int): IO[String] = for {
    after <- IO.ref(false) // the release has completed
    leaked <- IO.ref(false) // the body ran after the release completed
    alloc <- Supervisor[IO](await).allocated
    (sup, rel) = alloc
    f <- (IO.cede.replicateA_(k) *> sup.supervise(IO.sleep(5.millis) *> after.get.flatMap(leaked.set))).attempt.start
    _ <- (IO.cede.replicateA_(j) *> rel *> after.set(true))
    r <- f.join
    _ <- IO.sleep(20.millis)
    l <- leaked.get
  } yield {
    val kind = r match {
      case Outcome.Succeeded(io) => io.map(_.fold(_ => "rejected", _ => "accepted")).unsafeRunSync()
      case other => other.toString
    }
    s"$kind${if (l) "+LEAK" else ""}"
  }

  def main(args: Array[String]): Unit =
    for (await <- List(false, true)) {
      val res = (for { k <- 0 to 6; j <- 0 to 6 } yield (k, j)).toList
        .flatTraverse { case (k, j) => round(await, k, j).replicateA(10) }
        .unsafeRunSync()
      println(s"S3 await=$await: ${res.groupBy(identity).view.mapValues(_.size).toMap}")
    }
}
