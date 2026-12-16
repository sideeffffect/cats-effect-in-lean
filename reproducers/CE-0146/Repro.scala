//> using scala 3.3.7
//> using dep org.typelevel::cats-effect:3.7.1

// CE-0146: `Resource#guaranteeCase` does not release the acquired resource when the finalizer
// function `fin` throws for `Outcome.Succeeded`. The error reaches the caller, but the release of
// the resource never runs, also under `use`.
//
// `Resource#guaranteeCase` (kernel/shared/src/main/scala/cats/effect/kernel/Resource.scala:593-608):
//
//   Resource.applyFull { poll =>
//     poll(this.allocatedCase).guaranteeCase {
//       case Outcome.Succeeded(ft) =>
//         fin(Outcome.Succeeded(Resource.eval(ft.map(_._1)))).use_.handleErrorWith { e =>
//           ft.flatMap(_._2(ExitCase.Errored(e))).handleError(_ => ()) >> F.raiseError(e)
//         }
//       ...
//
// The handler releases the resource when `fin(...).use_` fails. But `fin(...)` (and `use_`) is
// evaluated as the receiver of `.handleErrorWith`, before the handler exists. If `fin` throws, the
// throw leaves the `flatTap` function of `IO#guaranteeCase` (IO.scala:529); the run loop makes it
// the error, but no handler calls `_._2(...)`. The `Allocate` of `applyFull` fails, so `use` has no
// release to run. A `fin` that returns `Resource.raiseError(e)` is caught and releases.
//
// Scenarios (default runtime; the release of `make` sets a flag):
//   (A) make(acq)(rel).guaranteeCase(finThrow).use_                       -> Left, rel not run
//   (B) make(acq)(rel).guaranteeCase(finThrow).allocated                  -> Left, rel not run
//   (C) MonadCancel[Resource[IO, *]].guaranteeCase(make(..))(finThrow).use_ -> Left, rel not run
//   (T1) twin: fin returns Resource.raiseError for Succeeded, use_        -> Left, rel run
//   (T2) twin: a copy of guaranteeCase with `F.unit >> fin(...).use_`, use_ -> Left, rel run
// `finThrow` throws for `Succeeded` and returns `Resource.unit` otherwise.
// REPRODUCED if (A)-(C) do not run `rel` and both twins run it.

import cats.effect.*
import cats.effect.kernel.Resource.ExitCase
import cats.syntax.all.*
import cats.effect.unsafe.implicits.global

object Repro {
  type RIO[A] = Resource[IO, A]
  type Fin = Outcome[RIO, Throwable, Unit] => RIO[Unit]
  final case class Boom() extends RuntimeException("boom")

  /** Runs `body` with a resource whose release sets the flag; returns (result, released). */
  def scenario[A](body: RIO[Unit] => IO[A]): (A, Boolean) =
    (for {
      released <- IO.ref(false)
      res = Resource.make(IO.unit)(_ => released.set(true))
      a <- body(res)
      r <- released.get
    } yield (a, r)).unsafeRunSync()

  val finThrow: Fin = {
    case Outcome.Succeeded(_) => throw Boom()
    case _ => Resource.unit
  }
  val finRaise: Fin = {
    case Outcome.Succeeded(_) => Resource.raiseError[IO, Unit, Throwable](Boom())
    case _ => Resource.unit
  }

  /** Twin T2: `Resource#guaranteeCase` with the user call inside the handler (`F.unit >> ...`). */
  def guaranteeCaseFixed[A](self: RIO[A])(fin: Outcome[RIO, Throwable, A] => RIO[Unit]): RIO[A] =
    Resource.applyFull { poll =>
      poll(self.allocatedCase).guaranteeCase {
        case Outcome.Succeeded(ft) =>
          (IO.unit >> fin(Outcome.Succeeded(Resource.eval(ft.map(_._1)))).use_).handleErrorWith { e =>
            ft.flatMap(_._2(ExitCase.Errored(e))).handleError(_ => ()) >> IO.raiseError(e)
          }
        case Outcome.Errored(e) => fin(Outcome.Errored(e)).use_.handleError(_ => ())
        case Outcome.Canceled() => fin(Outcome.Canceled()).use_
      }
    }

  def show(label: String, r: (Either[Throwable, ?], Boolean)): Unit =
    println(f"$label%-44s ${r._1.left.map(_.getClass.getSimpleName)}, released = ${r._2}")

  def main(args: Array[String]): Unit = {
    val a = scenario(res => res.guaranteeCase(finThrow).use_.attempt)
    show("(A) fin throws, use_:", a)
    val b = scenario(res => res.guaranteeCase(finThrow).allocated.attempt)
    show("(B) fin throws, allocated:", b)
    val c = scenario(res => MonadCancel[RIO, Throwable].guaranteeCase(res)(finThrow).use_.attempt)
    show("(C) fin throws, MonadCancel[Resource], use_:", c)
    val t1 = scenario(res => res.guaranteeCase(finRaise).use_.attempt)
    show("(T1) twin fin raises, use_:", t1)
    val t2 = scenario(res => guaranteeCaseFixed(res)(finThrow).use_.attempt)
    show("(T2) twin fixed copy, fin throws, use_:", t2)

    val leaks = List(a, b, c).forall { case (e, rel) => e.isLeft && !rel }
    val twins = List(t1, t2).forall { case (e, rel) => e.isLeft && rel }
    println(if (leaks && twins) "REPRODUCED CE-0146" else "NOT REPRODUCED CE-0146")
  }
}
