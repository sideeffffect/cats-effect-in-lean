//> using scala 3.3.7
//> using dep org.typelevel::cats-effect:3.7.1

// Track N6 probe: CE-0145 follow-up paths and Resource#guaranteeCase (fin throws on Succeeded).
import cats.~>
import cats.effect.*
import cats.effect.kernel.Resource.ExitCase
import cats.syntax.all.*
import cats.effect.syntax.all.*
import cats.effect.unsafe.implicits.global
import scala.concurrent.ExecutionContext

object Probe {
  type RIO[A] = Resource[IO, A]
  final case class Boom() extends RuntimeException("boom")

  def scenario[A](body: Resource[IO, Unit] => IO[A]): (A, Boolean) =
    (for {
      released <- IO.ref(false)
      res = Resource.make(IO.unit)(_ => released.set(true))
      a <- body(res)
      r <- released.get
    } yield (a, r)).unsafeRunSync()

  def thrower[A](u: Any): A = throw Boom()

  def show(label: String, r: (Either[Throwable, ?], Boolean)): Unit =
    println(f"$label%-44s ${r._1.left.map(_.getClass.getSimpleName)}, released = ${r._2}")

  // fin throws only for Succeeded
  def finThrow(oc: Outcome[RIO, Throwable, Unit]): Resource[IO, Unit] = oc match {
    case Outcome.Succeeded(_) => throw Boom()
    case _ => Resource.unit
  }
  def finRaise(oc: Outcome[RIO, Throwable, Unit]): Resource[IO, Unit] = oc match {
    case Outcome.Succeeded(_) => Resource.raiseError[IO, Unit, Throwable](Boom())
    case _ => Resource.unit
  }
  // kernel default MonadCancel#guaranteeCase (MonadCancel.scala), F = RIO
  def kernelGuaranteeCase[A](fa: Resource[IO, A])(
      fin: Outcome[RIO, Throwable, A] => Resource[IO, Unit]): Resource[IO, A] = {
    val F = MonadCancel[RIO, Throwable]
    F.uncancelable { poll =>
      val finalized = F.onCancel(poll(fa), fin(Outcome.canceled))
      val handled = F.onError(finalized) { case e => F.handleError(fin(Outcome.errored(e)))(_ => ()) }
      F.flatTap(handled)(a => fin(Outcome.succeeded(F.pure(a))))
    }
  }

  def main(args: Array[String]): Unit = {
    show("(G1) guaranteeCase fin throws, use_:", scenario(r => r.guaranteeCase(finThrow).use_.attempt))
    show("(G2) guaranteeCase fin throws, allocated:", scenario(r => r.guaranteeCase(finThrow).allocated.attempt))
    show("(G3) MonadCancel[Resource].guaranteeCase, use_:", scenario(r => MonadCancel[RIO, Throwable].guaranteeCase(r)(finThrow).use_.attempt))
    show("(G4) guaranteeCase fin raises, use_:", scenario(r => r.guaranteeCase(finRaise).use_.attempt))
    show("(G5) kernel default, fin throws, use_:", scenario(r => kernelGuaranteeCase(r)(finThrow).use_.attempt))
    show("(G6) guarantee (const fin), use_:", scenario(r => r.guarantee(Resource.unit).use_.attempt))
    // follow-ups of CE-0145
    show("(B1) both, this throws, use_:", scenario(r => r.flatMap(thrower[Resource[IO, Unit]]).both(Resource.unit[IO]).use_.attempt))
    show("(B2) both, this throws, allocated:", scenario(r => r.flatMap(thrower[Resource[IO, Unit]]).both(Resource.unit[IO]).allocated.attempt))
    show("(B3) parTupled, that throws, allocated:", scenario(r => (Resource.unit[IO], r.flatMap(thrower[Resource[IO, Unit]])).parTupled.allocated.attempt))
    show("(B4) combineK, this throws, allocated:", scenario(r => r.flatMap(thrower[Resource[IO, Unit]]).combineK(Resource.unit[IO]).allocated.attempt))
    val idK: IO ~> IO = new (IO ~> IO) { def apply[A](fa: IO[A]) = fa }
    show("(M1) mapK, f0 throws, use_:", scenario(r => r.flatMap(thrower[Resource[IO, Unit]]).mapK(idK).use_.attempt))
    show("(M2) mapK, f0 throws, allocated:", scenario(r => r.flatMap(thrower[Resource[IO, Unit]]).mapK(idK).allocated.attempt))
    show("(E1) evalOn, f0 throws, use_:", scenario(r => r.flatMap(thrower[Resource[IO, Unit]]).evalOn(ExecutionContext.global).use_.attempt))
    show("(S1) start, f0 throws, join:", scenario(r => r.flatMap(thrower[Resource[IO, Unit]]).start.use(f => f.join.use(IO.pure)).attempt))
    show("(H1) handleErrorWith, f0 throws, use_:", scenario(r => r.flatMap(thrower[Resource[IO, Unit]]).handleErrorWith(_ => Resource.unit[IO]).use_.attempt))
    show("(R1) race, f0 throws, use_:", scenario(r => r.flatMap(thrower[Resource[IO, Unit]]).race(Resource.never[IO, Unit]).use_.attempt))
    show("(U1) memoize, f0 throws, use:", scenario(r => r.flatMap(thrower[Resource[IO, Unit]]).memoize.use(_.use_).attempt))
  }
}
