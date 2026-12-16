//> using scala 3.3.7
//> using dep org.typelevel::cats-effect:3.7.1

// Track N12 (review batch 36 N1): Resource release functions and the CE-0160 path.
// T4a: makeCase release throws only for Errored (the IO.scala:527 path).
// T4b: the raise twin. T1a: make release that always throws (called early, when acquire ends).
// T2a: onFinalizeCase f that always throws (called early with Canceled, IO.scala:525).
// T2c: onFinalizeCase f that throws only for Errored.
import cats.effect.*
import cats.effect.kernel.Resource
import cats.effect.unsafe.implicits.global
import scala.util.Try

object ProbeN1 {
  final case class E(n: Int) extends RuntimeException(s"E$n")
  def outcome[A](io: IO[A]): (String, List[String]) = {
    val reported = new java.util.concurrent.ConcurrentLinkedQueue[String]()
    val ec = new scala.concurrent.ExecutionContext {
      def execute(r: Runnable): Unit = global.compute.execute(r)
      def reportFailure(t: Throwable): Unit = { reported.add(t.getMessage); () }
    }
    val r = Try(io.evalOn(ec).attempt.unsafeRunSync()).fold(t => s"thrown $t", _.toString)
    (r, reported.toArray.toList.map(_.toString))
  }
  def main(args: Array[String]): Unit = {
    var useRan = 0
    val src: IO[Int] = IO { useRan += 1 } *> IO.raiseError(E(1))
    def p(n: String, io: IO[Int]): Unit = { useRan = 0; val o = outcome(io); println(s"$n: result ${o._1}, reported ${o._2}, use ran $useRan") }
    p("T4a makeCase, release throws E2 for Errored", Resource.makeCase(IO.unit) { case (_, Resource.ExitCase.Errored(_)) => throw E(2); case _ => IO.unit }.use(_ => src))
    p("T4b makeCase, release raises E2 for Errored", Resource.makeCase(IO.unit) { case (_, Resource.ExitCase.Errored(_)) => IO.raiseError(E(2)); case _ => IO.unit }.use(_ => src))
    p("T1a make, release always throws E2", Resource.make(IO.unit)(_ => (throw E(2)): IO[Unit]).use(_ => src))
    p("T1b make, release raises E2", Resource.make(IO.unit)(_ => IO.raiseError[Unit](E(2))).use(_ => src))
    p("T2a onFinalizeCase, f always throws E2", Resource.unit[IO].onFinalizeCase(_ => throw E(2)).use(_ => src))
    p("T2c onFinalizeCase, f throws E2 for Errored", Resource.unit[IO].onFinalizeCase { case Resource.ExitCase.Errored(_) => throw E(2); case _ => IO.unit }.use(_ => src))
    p("T2d onFinalizeCase, f raises E2 for Errored", Resource.unit[IO].onFinalizeCase { case Resource.ExitCase.Errored(_) => IO.raiseError(E(2)); case _ => IO.unit }.use(_ => src))
  }
}
