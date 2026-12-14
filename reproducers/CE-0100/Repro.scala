//> using scala 3.3.7
//> using dep org.typelevel::cats-effect-testkit:3.7.1

// CE-0100: after a `NonEmptyHotswap` (or the deprecated `Hotswap`) is finalized, `get` raises
// `IllegalStateException("Hotswap already finalized")` but keeps the shared semaphore permit it
// took. A later `swap` (or `Hotswap#clear`) then waits forever for the exclusive lock
// (`acquireN(Long.MaxValue)`) instead of raising "Cannot swap after finalization"; the resource
// that `swap` acquired is not released while it waits.
//
// NonEmptyHotswap.scala at v3.7.1: `get` = `Resource.makeFull { poll => poll(semaphore.acquire) *>
// state.get.flatMap { case Acquired(r, _) => F.pure(r); case _ => raise(...) } }(_ =>
// semaphore.release)` (:131-138). When the acquire effect raises, `makeFull` registers no release,
// so the permit taken by `semaphore.acquire` is never given back. `swap` (:121-129) allocates
// `next`, then takes `exclusive` = `semaphore.acquireN(Long.MaxValue)` (:114-116), which never
// completes while one permit is missing. Scaladoc of `swap` (:69-70, Hotswap.scala:69-70): "If swap
// is called after the lifetime of the NonEmptyHotswap is over, it will raise an error, but will
// ensure that all resources are finalized before returning." Scaladoc of `Hotswap#clear`
// (Hotswap.scala:83-86): "Calling clear after the lifetime of this Hotswap results in an error."
//
// Scenarios (all under TestControl, then (A) again on the default runtime):
//   (A) NonEmptyHotswap: allocated + close; get.use_ (raises); swap(res) races a 10 s sleep.
//   (B) deprecated Hotswap: create.allocated + close; get.use_ (raises); clear races a 10 s sleep.
//   (C) control: NonEmptyHotswap, close, swap(res) without the get: raises at once, res released.
//   (D) default runtime: 4 fibers call get.use_ in a loop while the hotswap is released: a get
//       that takes its permit before the close sets Finalized and reads the state after keeps the
//       permit, and the release (exclusive.surround) waits forever (20 runs; printed, not part of
//       the REPRODUCED condition, it depends on timing; a copy of NonEmptyHotswap whose get gives
//       the permit back hangs in 0/40 runs: reproducers/CE-0100/ControlD.scala, 2026-12-14: 39/40 vs 0/40).
// The last line is REPRODUCED CE-0100 if (A) and (B) are still pending after 10 s with res not
// released, and (C) raises IllegalStateException with res released.

package cats.effect.repro0100 {

import cats.effect.*
import cats.effect.std.{Hotswap, NonEmptyHotswap}
import cats.effect.testkit.TestControl
import scala.annotation.nowarn
import scala.concurrent.duration.*
import cats.syntax.all.*

object Repro extends IOApp.Simple {
  val id = "CE-0100"

  def name(e: Throwable): String = s"${e.getClass.getSimpleName}(${e.getMessage})"

  def res(released: Ref[IO, Int]): Resource[IO, Unit] =
    Resource.make(IO.unit)(_ => released.update(_ + 1))

  /** "pending" if `op` did not complete within `d`, with the release count at that time. */
  def within(d: FiniteDuration, released: Ref[IO, Int])(op: IO[Unit]): IO[String] =
    IO.race(op.attempt, IO.sleep(d) *> released.get).map {
      case Left(Left(e)) => s"raised ${name(e)}"
      case Left(Right(_)) => "returned"
      case Right(n) => s"pending after $d, released=$n"
    }

  val scenarioA: IO[String] = for {
    released <- Ref[IO].of(0)
    alloc <- NonEmptyHotswap[IO, Unit](Resource.unit).allocated
    (hs, close) = alloc
    _ <- close
    g <- hs.get.use_.attempt
    s <- within(10.seconds, released)(hs.swap(res(released)))
  } yield s"(A) get: ${g.left.map(name)}; swap: $s"

  @nowarn("cat=deprecation")
  val scenarioB: IO[String] = for {
    released <- Ref[IO].of(0)
    alloc <- Hotswap.create[IO, Unit].allocated
    (hs, close) = alloc
    _ <- hs.swap(res(released))
    _ <- close
    n0 <- released.get
    g <- hs.get.use_.attempt
    c <- within(10.seconds, released)(hs.clear)
  } yield s"(B) released at close=$n0; get: ${g.left.map(name)}; clear: $c"

  /** (D) a `get` concurrent with the close, on the default runtime: 4 fibers run `get.use_` 200
    * times each; 50 µs later the `Resource` of the hotswap is released. A `get` that took its
    * permit before the close set `Finalized` and reads the state after it keeps the permit, and the
    * release waits forever (later `get`s queue behind it). True if the release is still pending
    * 3 s later. */
  val scenarioD: IO[Boolean] = for {
    alloc <- NonEmptyHotswap[IO, Unit](Resource.unit).allocated
    (hs, close) = alloc
    fs <- List.fill(4)(hs.get.use_.attempt.replicateA_(200)).traverse(_.start)
    _ <- IO.sleep(50.micros)
    c <- close.start
    _ <- fs.traverse_(_.joinWithNever.timeout(2.seconds).attempt)
    r <- c.joinWithNever.timeout(1.second).attempt
    _ <- fs.traverse_(_.cancel)
  } yield r.isLeft

  val scenarioC: IO[String] = for {
    released <- Ref[IO].of(0)
    alloc <- NonEmptyHotswap[IO, Unit](Resource.unit).allocated
    (hs, close) = alloc
    _ <- close
    s <- within(10.seconds, released)(hs.swap(res(released)))
    n <- released.get
  } yield s"(C) swap: $s; released=$n"

  def run: IO[Unit] = for {
    a <- TestControl.executeEmbed(scenarioA)
    b <- TestControl.executeEmbed(scenarioB)
    c <- TestControl.executeEmbed(scenarioC)
    _ <- IO.println(a)
    _ <- IO.println(b)
    _ <- IO.println(c)
    released <- Ref[IO].of(0)
    alloc <- NonEmptyHotswap[IO, Unit](Resource.unit).allocated
    _ <- alloc._2
    _ <- alloc._1.get.use_.attempt
    rt <- within(1.second, released)(alloc._1.swap(res(released)))
    _ <- IO.println(s"(A) default runtime: swap: $rt")
    d <- scenarioD.replicateA(20)
    _ <- IO.println(s"(D) default runtime, get concurrent with the close: release hangs in ${d.count(identity)}/20 runs")
    ok = a.contains("pending after 10 seconds, released=0") &&
      b.contains("clear: pending after 10 seconds, released=1") &&
      c.contains("raised IllegalStateException(Cannot swap after finalization); released=1") &&
      rt.contains("pending after 1 second, released=0")
    _ <- IO.println(if (ok) s"REPRODUCED $id" else s"NOT REPRODUCED $id")
  } yield ()
}
}
