//> using scala 3.3.7
//> using dep org.typelevel::cats-effect:3.7.1

// Track N12, family E: an error that a racing combinator RETURNS (as its result or as an
// Outcome.Errored value) must not also be reported as an unhandled fiber error
// (IOFiber.scala:1099-1104 reports an Errored fiber that has no join callback when it ends).
// Twins: IO's native racePair (IO.scala) vs the kernel default racePair (GenConcurrent.scala:
// 339-364 at v3.7.1) that Resource's Spawn instance and the OptionT instance (:483-488,
// super.racePair) use.
// Each case runs n times; "reported" = runs where the error B reached reportFailure.
import cats.effect.*
import cats.effect.kernel.{Resource, Outcome}
import cats.data.OptionT
import cats.effect.unsafe.implicits.global
import cats.syntax.all.*
import scala.concurrent.duration.*

object ProbeE {
  final class B extends RuntimeException("B")
  type RIO[x] = Resource[IO, x]
  val RS = Spawn[RIO]

  def run(io: IO[Any]): (String, Int) = {
    val reported = new java.util.concurrent.atomic.AtomicInteger(0)
    val ec = new scala.concurrent.ExecutionContext {
      def execute(r: Runnable): Unit = global.compute.execute(r)
      def reportFailure(t: Throwable): Unit = t match {
        case _: B => reported.incrementAndGet(); ()
        case _ => ()
      }
    }
    val r = io.evalOn(ec).attempt.unsafeRunSync() match {
      case Left(_: B) => "Left(B)"
      case Left(t) => s"Left($t)"
      case Right(v) => v.toString.take(40).replaceAll("@[0-9a-f]+", "")
    }
    // give the runtime time to run reportFailure of fibers that end late
    Thread.sleep(2)
    (r, reported.get)
  }

  def main(args: Array[String]): Unit = {
    val n = if (args.nonEmpty) args(0).toInt else 200
    def raiseAfter(d: FiniteDuration): IO[Unit] = IO.sleep(d) *> IO.raiseError(new B)
    val cases: List[(String, FiniteDuration => IO[Any])] = List(
      "IO.bothOutcome(unit, raise)" -> (d => Spawn[IO].bothOutcome(IO.unit, raiseAfter(d))),
      "IO.raceOutcome(raise, never)" -> (d => Spawn[IO].raceOutcome(raiseAfter(d), IO.never[Unit])),
      "IO.race(raise, never)" -> (d => IO.race(raiseAfter(d), IO.never[Unit])),
      "IO.racePair(raise, never)+cancel" -> (d => IO.racePair(raiseAfter(d), IO.never[Unit]).flatMap {
        case Left((oc, f)) => f.cancel.as(oc); case Right((f, oc)) => f.cancel.as(oc) }),
      "IO.both(unit, raise)" -> (d => IO.both(IO.unit, raiseAfter(d))),
      "Resource bothOutcome(unit, raise)" -> (d => RS.bothOutcome(Resource.unit[IO], Resource.eval(raiseAfter(d))).use(IO.pure)),
      "Resource raceOutcome(raise, never)" -> (d => RS.raceOutcome(Resource.eval(raiseAfter(d)), Resource.never[IO, Unit]).use(IO.pure)),
      "Resource race(raise, never)" -> (d => Resource.eval(raiseAfter(d)).race(Resource.never[IO, Unit]).use(IO.pure)),
      "Resource racePair(raise, never)+cancel" -> (d => RS.racePair(Resource.eval(raiseAfter(d)), Resource.never[IO, Unit]).flatMap {
        case Left((oc, f)) => f.cancel.as(oc.toString); case Right((f, oc)) => f.cancel.as(oc.toString) }.use(IO.pure)),
      "Resource both(unit, raise)" -> (d => Resource.unit[IO].both(Resource.eval(raiseAfter(d))).use(IO.pure)),
      "Resource start(raise).join" -> (d => Resource.eval(raiseAfter(d)).start.flatMap(_.join).use(IO.pure)),
      "OptionT raceOutcome(raise, never)" -> (d => Spawn[[x] =>> OptionT[IO, x]].raceOutcome(OptionT.liftF(raiseAfter(d)), OptionT.liftF(IO.never[Unit])).value),
      "IO start(raise).join" -> (d => raiseAfter(d).start.flatMap(_.join)),
      "IO start(raise), sleep, join" -> (d => raiseAfter(d).start.flatMap(f => IO.sleep(5.millis) *> f.join))
    )
    for ((name, c) <- cases) {
      val rs = (0 until n).map(i => run(c(if (i % 2 == 0) 0.millis else 1.millis)))
      val results = rs.map(_._1).groupBy(identity).view.mapValues(_.size).toMap
      val rep = rs.count(_._2 > 0)
      println(f"$name%-40s runs $n reported $rep%4d results $results")
    }
  }
}
