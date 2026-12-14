//> using scala 3.3.7
//> using dep org.typelevel::cats-effect:3.7.1

// CE-0100, scenario D control (review batch 19, condition C3). Not the reproducer: `Repro.scala`
// prints `REPRODUCED CE-0100`. This file runs scenario D (4 fibers call `get.use_` 200 times each,
// the hotswap is released 50 µs later, default runtime) 40 times on two implementations:
//   original: `cats.effect.std.NonEmptyHotswap` of v3.7.1;
//   fixed:    `FixedHotswap` below, a copy of `NonEmptyHotswap.apply` (NonEmptyHotswap.scala:88-153
//             at v3.7.1) with one change in `get`: on a finalized state it gives the permit back
//             before it raises (`semaphore.release *> raise(...)`), the fix of `bugs/CE-0100.yaml`.
// A run "hangs" if the release is still pending 1 s after the `get` fibers ended or timed out.
// Expected: original hangs in most runs; fixed hangs in 0 of 40.
// Run: scala-cli run reproducers/CE-0100/ControlD.scala

package cats.effect.repro0100d {

import cats.effect.*
import cats.effect.kernel.Resource
import cats.effect.std.{NonEmptyHotswap, Semaphore}
import cats.syntax.all.*
import scala.concurrent.duration.*

/** The two operations of `NonEmptyHotswap` (a sealed trait, so the copy cannot extend it). */
trait Hs[F[_], R] {
  def swap(next: Resource[F, R]): F[Unit]
  def get: Resource[F, R]
}

/** Copy of `NonEmptyHotswap.apply` (v3.7.1) with the fix in `get`; the only other change is the
  * result type (`Hs` instead of the sealed `NonEmptyHotswap`). */
object FixedHotswap {
  def apply[F[_], R](initial: Resource[F, R])(
      implicit F: Concurrent[F]): Resource[F, Hs[F, R]] =
    Resource.eval(Semaphore[F](Long.MaxValue)).flatMap { semaphore =>
      sealed abstract class State
      case class Acquired(r: R, fin: F[Unit]) extends State
      case object Finalized extends State

      def initialize: F[Ref[F, State]] =
        F.uncancelable { poll =>
          poll(initial.allocated).flatMap {
            case (r, fin) =>
              exclusive.mapK(poll).onCancel(Resource.eval(fin)).surround {
                F.ref(Acquired(r, fin))
              }
          }
        }

      def finalize(state: Ref[F, State]): F[Unit] =
        state.getAndSet(Finalized).flatMap {
          case Acquired(_, finalizer) => exclusive.surround(finalizer)
          case Finalized => raise("NonEmptyHotswap already finalized")
        }

      def raise[A](message: String): F[A] =
        F.raiseError[A](new IllegalStateException(message))

      def exclusive: Resource[F, Unit] =
        Resource.makeFull[F, Unit](poll => poll(semaphore.acquireN(Long.MaxValue)))(_ =>
          semaphore.releaseN(Long.MaxValue))

      Resource.make(initialize)(finalize).map { state =>
        new Hs[F, R] {

          override def swap(next: Resource[F, R]): F[Unit] =
            F.uncancelable { poll =>
              poll(next.allocated).flatMap {
                case (r, fin) =>
                  exclusive.mapK(poll).onCancel(Resource.eval(fin)).surround {
                    swapFinalizer(Acquired(r, fin))
                  }
              }
            }

          override def get: Resource[F, R] =
            Resource.makeFull[F, R] { poll =>
              poll(semaphore.acquire) *>
                state.get.flatMap {
                  case Acquired(r, _) => F.pure(r)
                  // the fix: give the permit back before raising
                  case _ => semaphore.release *> raise("Hotswap already finalized")
                }
            }(_ => semaphore.release)

          private def swapFinalizer(next: State): F[Unit] =
            state.flatModify {
              case Acquired(_, fin) =>
                next -> fin
              case Finalized =>
                val fin = next match {
                  case Acquired(_, fin) => fin
                  case _ => F.unit
                }
                Finalized -> (fin *> raise[Unit]("Cannot swap after finalization"))
            }
        }
      }
    }
}

object ControlD extends IOApp.Simple {

  /** Scenario D of `Repro.scala` on the hotswap that `mk` builds. True if the release hangs. */
  def scenarioD(mk: Resource[IO, Hs[IO, Unit]]): IO[Boolean] = for {
    alloc <- mk.allocated
    (hs, close) = alloc
    fs <- List.fill(4)(hs.get.use_.attempt.replicateA_(200)).traverse(_.start)
    _ <- IO.sleep(50.micros)
    c <- close.start
    _ <- fs.traverse_(_.joinWithNever.timeout(2.seconds).attempt)
    r <- c.joinWithNever.timeout(1.second).attempt
    _ <- fs.traverse_(_.cancel)
  } yield r.isLeft

  def run: IO[Unit] = for {
    o <- scenarioD(NonEmptyHotswap[IO, Unit](Resource.unit).map(h => new Hs[IO, Unit] { def swap(n: Resource[IO, Unit]) = h.swap(n); def get = h.get })).replicateA(40)
    _ <- IO.println(s"(D) original NonEmptyHotswap: release hangs in ${o.count(identity)}/40 runs")
    f <- scenarioD(FixedHotswap[IO, Unit](Resource.unit)).replicateA(40)
    _ <- IO.println(s"(D) fixed copy (release before raise): release hangs in ${f.count(identity)}/40 runs")
  } yield ()
}
}
