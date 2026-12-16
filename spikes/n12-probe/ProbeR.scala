//> using scala 3.3.7
//> using dep org.typelevel::cats-effect:3.7.1

// Track N12, family R: the issue #4489 Resource tests ("acquired resource is released when `use_`
// ends", ResourceSpec at v3.7.1) run upstream only for `timeout` and `Spawn[Resource].racePair`.
// This probe runs the same check on the twin combinators of Resource's GenTemporal instance.
// Counter: +1 at acquire, -1 at release. After `X.use_.attempt` the counter must be 0.
import cats.effect.*
import cats.effect.kernel.Resource
import cats.effect.unsafe.implicits.global
import cats.syntax.all.*
import cats.effect.syntax.all.*
import scala.concurrent.duration.*

object ProbeR {
  type R = Resource[IO, Unit]
  def mk(ref: Ref[IO, Int], acqSleep: FiniteDuration): R =
    Resource.make(ref.update(_ + 1) *> IO.sleep(acqSleep))(_ => ref.update(_ - 1))

  val cases: List[(String, (Ref[IO, Int], FiniteDuration) => Resource[IO, Any])] = List(
    "timeout(1ms)" -> ((r, s) => mk(r, s).timeout(1.millis)),
    "timeoutTo(1ms, unit)" -> ((r, s) => mk(r, s).timeoutTo(1.millis, Resource.unit[IO])),
    "race(res, sleep 1ms)" -> ((r, s) => Resource.eval(IO.unit) *> mk(r, s).race(Resource.sleep[IO](1.millis))),
    "race(sleep 1ms, res)" -> ((r, s) => Resource.sleep[IO](1.millis).race(mk(r, s))),
    "race(res, never)" -> ((r, s) => mk(r, s).race(Resource.never[IO, Unit])),
    "race(res, res)" -> ((r, s) => mk(r, s).race(mk(r, s))),
    "raceOutcome(res, sleep)" -> ((r, s) => Spawn[[x] =>> Resource[IO, x]].raceOutcome(mk(r, s), Resource.sleep[IO](1.millis))),
    "both(res, sleep)" -> ((r, s) => mk(r, s).both(Resource.sleep[IO](1.millis))),
    "both(res, raise)" -> ((r, s) => mk(r, s).both(Resource.eval(IO.sleep(1.millis) *> IO.raiseError[Unit](new Exception("B"))))),
    "bothOutcome(res, raise)" -> ((r, s) => Spawn[[x] =>> Resource[IO, x]].bothOutcome(mk(r, s), Resource.eval(IO.sleep(1.millis) *> IO.raiseError[Unit](new Exception("B"))))),
    "parTupled(res, res)" -> ((r, s) => (mk(r, s), mk(r, s)).parTupled),
    "racePair(res, sleep) + cancel loser" -> ((r, s) => Spawn[[x] =>> Resource[IO, x]].racePair(mk(r, s), Resource.sleep[IO](1.millis)).flatMap {
      case Left((_, f)) => f.cancel; case Right((f, _)) => f.cancel }),
    "start.cancel" -> ((r, s) => mk(r, s).start.flatMap(f => Resource.sleep[IO](1.millis) *> f.cancel)),
    "start.join" -> ((r, s) => mk(r, s).start.flatMap(_.join)),
    "memoize, inner never used" -> ((r, s) => mk(r, s).memoize.void),
    "memoize, inner used" -> ((r, s) => mk(r, s).memoize.flatMap(identity))
  )

  def main(args: Array[String]): Unit = {
    val n = if (args.nonEmpty) args(0).toInt else 300
    val sleeps = List(0.millis, 1.millis, 2.millis)
    for ((name, c) <- cases) {
      val prog = (0 until n).toList.traverse { i =>
        IO.ref(0).flatMap { ref =>
          c(ref, sleeps(i % sleeps.size)).use_.attempt.timeout(5.seconds).attempt *> ref.get
        }
      }
      val res = prog.unsafeRunSync()
      val leaks = res.count(_ != 0)
      println(f"$name%-38s runs $n leaks $leaks values ${res.groupBy(identity).view.mapValues(_.size).toMap}")
    }
  }
}
