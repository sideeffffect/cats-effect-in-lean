//> using scala 3.3.7
//> using dep org.typelevel::cats-effect:3.7.1

// Track N10, tenth search round: smoke probe on the real library (not a reproducer).
import cats.effect.*
import cats.effect.std.*
import cats.effect.kernel.Outcome
import cats.syntax.all.*
import cats.effect.unsafe.implicits.global
import scala.util.Try

object Probe {
  final class X(m: String) extends RuntimeException(m)
  def p(n: String, v: Any) = println(s"$n: $v")

  def main(args: Array[String]): Unit = {
    // C1: finalizer function called for Canceled on a run without cancel.
    val thrC: OutcomeIO[Int] => IO[Unit] = {
      case Outcome.Canceled() => throw new X("C")
      case _ => IO.unit
    }
    val raiC: OutcomeIO[Int] => IO[Unit] = {
      case Outcome.Canceled() => IO.raiseError(new X("C"))
      case _ => IO.unit
    }
    p("E IO.pure(1).guaranteeCase(throw on Canceled)", Try(IO.pure(1).guaranteeCase(thrC).attempt.unsafeRunSync()))
    p("F IO.pure(1).guaranteeCase(raise on Canceled)", Try(IO.pure(1).guaranteeCase(raiC).attempt.unsafeRunSync()))
    p("G IO.unit.bracketCase(throw on Canceled)", Try(IO.unit.bracketCase(_ => IO.pure(1))((_, oc) => thrC(oc)).attempt.unsafeRunSync()))
    p("G2 IO.pure(1).guarantee-style via MonadCancel[IO]", Try(MonadCancel[IO, Throwable].guaranteeCase(IO.pure(1))(thrC).attempt.unsafeRunSync()))
    // side effects of the function body
    var seen = List.empty[String]
    val rec: OutcomeIO[Int] => IO[Unit] = oc => { seen = seen :+ oc.toString.takeWhile(_ != '('); IO.unit }
    IO.pure(1).guaranteeCase(rec).unsafeRunSync()
    p("I function calls for IO.pure(1).guaranteeCase", seen)
    seen = Nil
    IO.unit.bracketCase(_ => IO.pure(1))((_, oc) => rec(oc)).unsafeRunSync()
    p("I2 function calls for bracketCase", seen)
    // Resource twin
    p("J Resource.makeCase(throw on Canceled).use", Try(Resource.makeCase(IO.unit) {
      case (_, Resource.ExitCase.Canceled) => throw new X("C")
      case _ => IO.unit
    }.use(_ => IO.pure(1)).attempt.unsafeRunSync()))
    var rseen = List.empty[String]
    Resource.makeCase(IO.unit)((_, ec) => { rseen = rseen :+ ec.toString; IO.unit }).use(_ => IO.pure(1)).unsafeRunSync()
    p("J2 Resource release calls", rseen)
    // SyncIO: kernel default guaranteeCase
    val sthrC: Outcome[SyncIO, Throwable, Int] => SyncIO[Unit] = {
      case Outcome.Canceled() => throw new X("C")
      case _ => SyncIO.unit
    }
    p("H SyncIO.pure(1).guaranteeCase(throw on Canceled)", Try(MonadCancel[SyncIO, Throwable].guaranteeCase(SyncIO.pure(1))(sthrC).attempt.unsafeRunSync()))
    // K: SyncIO kernel default, errored path throw vs raise (CE-0160 twin)
    val sthrE: Outcome[SyncIO, Throwable, Int] => SyncIO[Unit] = {
      case Outcome.Errored(_) => throw new X("E2")
      case _ => SyncIO.unit
    }
    val sraiE: Outcome[SyncIO, Throwable, Int] => SyncIO[Unit] = {
      case Outcome.Errored(_) => SyncIO.raiseError(new X("E2"))
      case _ => SyncIO.unit
    }
    p("K SyncIO errored, throw", Try(MonadCancel[SyncIO, Throwable].guaranteeCase(SyncIO.raiseError[Int](new X("E1")))(sthrE).attempt.unsafeRunSync()))
    p("K2 SyncIO errored, raise", Try(MonadCancel[SyncIO, Throwable].guaranteeCase(SyncIO.raiseError[Int](new X("E1")))(sraiE).attempt.unsafeRunSync()))
    // L: tryTakeN(Some(0)) across queue kinds: eager throw or in F
    def chk(n: String, mk: IO[QueueSource[IO, Int]]) = {
      val q = mk.unsafeRunSync()
      p(s"L $n tryTakeN(Some(0))", Try(q.tryTakeN(Some(0))).map(_.attempt.unsafeRunSync()))
    }
    chk("bounded(4)", Queue.bounded[IO, Int](4).widen)
    chk("bounded(0)", Queue.bounded[IO, Int](0).widen)
    chk("unbounded", Queue.unbounded[IO, Int].widen)
    chk("dropping(4)", Queue.dropping[IO, Int](4).widen)
    chk("circularBuffer(4)", Queue.circularBuffer[IO, Int](4).widen)
    chk("Dequeue.bounded(4)", Dequeue.bounded[IO, Int](4).widen)
    chk("PQueue.bounded(4)", PQueue.bounded[IO, Int](4).widen)
    println("DONE")
  }
}
