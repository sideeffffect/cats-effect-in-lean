//> using scala 3.3.7
//> using dep org.typelevel::cats-effect:3.7.1

// CE-0160: `IO#guaranteeCase` keeps the source error and reports the finalizer error when the
// finalizer returns `IO.raiseError(E2)`, but a finalizer function that THROWS E2 for
// `Outcome.Errored` replaces the source error E1 with E2, and E2 is not reported.
//
// core/shared/src/main/scala/cats/effect/IO.scala:523-530 at v3.7.1:
//   val onError: PartialFunction[Throwable, IO[Unit]] = {
//     case e => finalizer(Outcome.errored(e)).reportError       // :527
//   }
// `finalizer(...)` is called inside the `onError` handler before `.reportError` exists, so a throw
// leaves the handler and the run loop makes it the new error. `IO` otherwise treats a function that
// throws like one that returns `IO.raiseError` (IOSuite "catch exceptions thrown in flatMap
// functions"), and the `reportError` commits (40a7dde791, 4764d05e48) say: report the callback's
// error and re-raise the original error.
//
// Cases (source `IO.raiseError(E1)`; "reported" = errors given to the ExecutionContext's
// reportFailure):
//   (A) io.guaranteeCase(finalizer that throws E2 for Errored)
//   (B) io.guaranteeCase(finalizer that returns IO.raiseError(E2) for Errored)  (the twin)
//   (C) IO.unit.bracketCase(_ => io)(release that throws E2 for Errored)
//   (D) IO.unit.bracketCase(_ => io)(release that returns IO.raiseError(E2) for Errored)
//   (E) Resource.makeCase(IO.unit)(release that throws E2 for Errored).use(_ => io)  (information)
//   (F) Resource.makeCase(IO.unit)(release that returns IO.raiseError(E2) for Errored).use(_ => io)
// Expected: (A) = (B) = Left(E1), reported [E2]; (C) = (D) likewise.
// REPRODUCED if (A) differs from (B) or (C) differs from (D). (E) and (F) show the same cause
// through Resource#use (Resource.fold calls F.bracketFull, IO.scala:1826-1830, and the release
// call for Errored is the finalizer call of IO.scala:527); they do not change the condition.
// Track N12 (review batch 36 N1): (E) and (F) used Resource.make before. `Resource.make` calls
// `release(a)` when the acquire ends (Resource.scala:900-902, :826-831), so a `make` release that
// throws fails the acquire before `use` runs; that is not the IO.scala:527 path.

import cats.effect.*
import cats.effect.kernel.Resource
import cats.effect.unsafe.implicits.global
import scala.util.Try

object Repro {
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
    val thr: Outcome[IO, Throwable, Int] => IO[Unit] = {
      case Outcome.Errored(_) => throw E(2)
      case _ => IO.unit
    }
    val rai: Outcome[IO, Throwable, Int] => IO[Unit] = {
      case Outcome.Errored(_) => IO.raiseError(E(2))
      case _ => IO.unit
    }
    val thrR: Resource.ExitCase => IO[Unit] = {
      case Resource.ExitCase.Errored(_) => throw E(2)
      case _ => IO.unit
    }
    val raiR: Resource.ExitCase => IO[Unit] = {
      case Resource.ExitCase.Errored(_) => IO.raiseError(E(2))
      case _ => IO.unit
    }
    val src: IO[Int] = IO.raiseError(E(1))
    val a = outcome(src.guaranteeCase(thr))
    val b = outcome(src.guaranteeCase(rai))
    val c = outcome(IO.unit.bracketCase(_ => src)((_, oc) => thr(oc)))
    val d = outcome(IO.unit.bracketCase(_ => src)((_, oc) => rai(oc)))
    println(s"(A) guaranteeCase, finalizer throws E2:  result ${a._1}, reported ${a._2}")
    println(s"(B) guaranteeCase, finalizer raises E2:  result ${b._1}, reported ${b._2}")
    println(s"(C) bracketCase, release throws E2:      result ${c._1}, reported ${c._2}")
    println(s"(D) bracketCase, release raises E2:      result ${d._1}, reported ${d._2}")
    val e = outcome(Resource.makeCase(IO.unit)((_: Unit, ec: Resource.ExitCase) => thrR(ec)).use(_ => src))
    val f = outcome(Resource.makeCase(IO.unit)((_: Unit, ec: Resource.ExitCase) => raiR(ec)).use(_ => src))
    println(s"(E) Resource.makeCase, release throws E2: result ${e._1}, reported ${e._2}")
    println(s"(F) Resource.makeCase, release raises E2: result ${f._1}, reported ${f._2}")
    println(if (a != b || c != d) "REPRODUCED CE-0160" else "NOT REPRODUCED CE-0160")
  }
}
