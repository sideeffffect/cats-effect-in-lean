//> using scala 3.3.7
//> using dep org.typelevel::cats-effect:3.7.1
//> using options -Wconf:cat=deprecation:s

// CE-0149: `Hotswap#swap` (deprecated since 3.7.0, still public) does not always return the
// resource that it allocated. Scaladoc (std/shared/src/main/scala/cats/effect/std/Hotswap.scala:57-58
// at v3.7.1): "Allocates a new resource, closes the previous one if it exists, and returns the newly
// allocated `R`."
//
// Since 3.7.0, `Hotswap.create` wraps `NonEmptyHotswap.empty` (Hotswap.scala:105-119, swap at :109-113):
//   swap(next) = nes.swap(next.map(_.some)) *> get.use(_.get.pure[F])
// `nes.swap` installs `next` and releases the exclusive lock; `get.use` then reads the CURRENT
// resource. In between, another fiber can swap (so `swap` returns the other fiber's resource) or
// clear (so `_.get` of `None` throws NoSuchElementException, although the swap succeeded).
// Up to v3.6.x, `swap` returned its own `r` (`swapFinalizer(Acquired(r, fin)).as(r)`).
//
// Default runtime, 200 rounds each (the race needs two fibers at the same time):
//   (A) fibers 1 and 2 call `swap` at the same time; each resource allocates its fiber number.
//       Count the rounds where a `swap` returns the other fiber's number.
//   (B) fiber 1 calls `swap(r1)`, fiber 2 calls `clear` at the same time. Count the rounds where
//       `swap` raises NoSuchElementException.
// REPRODUCED if (A) or (B) counts at least one round. With Cats Effect 3.6.x both counts are 0.

import cats.effect.*
import cats.effect.std.Hotswap
import cats.effect.unsafe.implicits.global
import cats.syntax.all.*
import scala.concurrent.duration.*

object Repro {
  def res(i: Int): Resource[IO, Int] = Resource.make(IO.sleep(5.millis).as(i))(_ => IO.unit)

  /** (A): (result of fiber 1, result of fiber 2). */
  val roundA: IO[(Int, Int)] =
    Hotswap.create[IO, Int].use(hs => (hs.swap(res(1)), hs.swap(res(2))).parTupled)

  /** (B): the result of `swap(res(1))` while another fiber clears. */
  val roundB: IO[Either[Throwable, Int]] =
    Hotswap.create[IO, Int].use { hs =>
      (hs.swap(res(1)).attempt, IO.sleep(5.millis) *> hs.clear).parTupled.map(_._1)
    }

  def main(args: Array[String]): Unit = {
    val a = List.fill(200)(roundA.timeout(10.seconds).unsafeRunSync())
    val aBad = a.count(_ != (1, 2))
    println(s"(A) two concurrent swaps: $aBad/200 rounds where a swap returned the other fiber's resource; results ${a.distinct}")
    val b = List.fill(200)(roundB.timeout(10.seconds).unsafeRunSync())
    val bBad = b.count {
      case Left(_: NoSuchElementException) => true
      case _ => false
    }
    val bOther = b.collect { case Left(e) if !e.isInstanceOf[NoSuchElementException] => e.toString }.distinct
    println(s"(B) swap with a concurrent clear: $bBad/200 rounds with NoSuchElementException; other errors $bOther; results ${b.map(_.leftMap(_.getClass.getSimpleName)).distinct}")
    println(if (aBad > 0 || bBad > 0) "REPRODUCED CE-0149" else "NOT REPRODUCED CE-0149")
  }
}
