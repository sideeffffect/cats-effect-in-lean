//> using scala 3.3.7
//> using dep org.typelevel::cats-effect-testkit:3.7.1

// CE-0100 (draft): after a NonEmptyHotswap is finalized, `get` raises but keeps its shared
// semaphore permit; a later `swap` then waits forever for the exclusive lock.

package cats.effect.repro0100 {

import cats.effect.*
import cats.effect.std.NonEmptyHotswap
import cats.effect.testkit.TestControl
import scala.concurrent.duration.*

object Repro extends IOApp.Simple {
  val id = "CE-0100"

  def program: IO[String] = for {
    released <- Ref[IO].of(0)
    res = Resource.make(IO.unit)(_ => released.update(_ + 1))
    alloc <- NonEmptyHotswap[IO, Unit](Resource.pure(())).allocated
    (hs, close) = alloc
    _ <- close
    g <- hs.get.use_.attempt
    s <- hs.swap(res).attempt.timeout(10.seconds).attempt
    n <- released.get
  } yield s"get=${g.left.map(_.getClass.getSimpleName)} swap=${s.map(_.left.map(_.getClass.getSimpleName))} released=$n"

  def run: IO[Unit] = for {
    out <- TestControl.executeEmbed(program)
    _ <- IO.println(out)
    _ <- IO.println(if (out.contains("TimeoutException")) s"REPRODUCED $id" else s"NOT REPRODUCED $id")
  } yield ()
}
}
