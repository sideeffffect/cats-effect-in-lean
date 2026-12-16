//> using scala 3.3.7
//> using dep org.typelevel::cats-effect:3.7.1
//> using dep org.typelevel::cats-effect-testkit:3.7.1

// Track N6, task 2 probe: GenSpawn#race rule 3, GenSpawn#both rule 3 (IO uses the defaults,
// `IO.scala:1732-1733`, `:1788-1789`), `Ref#flatModify` mask, `MapRef.defaultedMapRef` access law.
import cats.effect.*
import cats.effect.std.MapRef
import cats.effect.testkit.TestControl
import cats.syntax.all.*
import cats.effect.unsafe.implicits.global
import scala.concurrent.duration.*

object Probe2 {
  def tc[A](io: IO[A]): String =
    TestControl.execute(io).flatMap { c => c.tickAll *> c.results }.unsafeRunSync().toString

  def main(args: Array[String]): Unit = {
    // R3: winner self-cancels; loser would succeed after 1 s. Rule 3: "the race returns the result of the loser".
    val r3 = IO.race(IO.canceled *> IO.never[Int], IO.sleep(1.second).as(7))
    println(s"R3 race(canceled, sleep 1s as 7): ${tc(r3)}")
    // R3b: the loser has already finished when the winner self-cancels.
    val r3b = IO.race(IO.cede *> IO.cede *> IO.canceled *> IO.never[Int], IO.pure(7))
    println(s"R3b race(cede;cede;canceled, pure 7): ${tc(r3b)}")
    // R3c: loser uncancelable
    val r3c = IO.race(IO.canceled *> IO.never[Int], IO.uncancelable(_ => IO.sleep(1.second).as(7)))
    println(s"R3c race(canceled, uncancelable(sleep 1s as 7)): ${tc(r3c)}")
    // B3: winner self-cancels; both is canceled, the loser canceled (finalizer runs).
    val b3 = IO.ref(false).flatMap { fin =>
      IO.both(IO.canceled *> IO.never[Int], IO.never[Int].onCancel(fin.set(true))).attempt.start
        .flatMap(f => IO.sleep(1.second) *> f.join.flatMap(o => fin.get.map(x => (o, x))))
    }
    println(s"B3 both(canceled, never.onCancel): ${tc(b3)}")
    // F1: flatModify effect is masked: outside cancel during the effect does not stop it.
    val f1 = IO.ref(0).flatMap { r =>
      r.flatModify(a => (a + 1, IO.sleep(2.seconds) *> r.update(_ + 10))).start
        .flatMap(f => IO.sleep(1.second) *> f.cancel *> f.join.flatMap(o => r.get.map(v => (o, v))))
    }
    println(s"F1 flatModify masked: ${tc(f1)}")
    // M1: defaultedMapRef: r.access.flatMap { case (v, s) => s(f(v)) } == r.tryUpdate(f).map(_.isDefined)
    val m1 = for {
      m <- MapRef.ofSingleImmutableMap[IO, Int, Int]()
      d = MapRef.defaultedMapRef(m, 0)
      a <- d(1).access.flatMap { case (v, s) => s(v + 1) }
      b <- d(2).tryUpdate(_ + 1)
      a0 <- d(3).access.flatMap { case (v, s) => s(v) } // set to the default: removes the key
      b0 <- d(4).tryUpdate(identity)
      g <- (d(1).get, d(2).get, d(3).get, d(4).get).tupled
    } yield (a, b, a0, b0, g)
    println(s"M1 defaultedMapRef access law: ${m1.unsafeRunSync()}")
    println("DONE Probe2")
  }
}
