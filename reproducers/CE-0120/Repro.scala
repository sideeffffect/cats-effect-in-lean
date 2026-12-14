//> using scala 3.3.7
//> using dep org.typelevel::cats-effect-testkit:3.7.1

// CE-0120: `Dequeue#tryOfferFrontN(list)` puts only the first element of `list` at the front of
// the dequeue. The other elements go to the back.
//
// Dequeue (std/.../Dequeue.scala at v3.7.1): `tryOfferFrontN(list) = _tryOfferN(list)(tryOfferFront)`
// (:479-480). `_tryOfferN` (:492-500) offers the head with the given function, then recurses with
// `tryOfferN(t)` (:497). That is `QueueSink#tryOfferN` (QueueSink.scala:57-58), which calls
// `QueueSink.tryOfferN(list, tryOffer)` (:63-72), and `tryOffer` of a dequeue is `tryOfferBack`
// (Dequeue.scala:490). So the recursion uses `tryOfferBack` for every
// element after the first. `tryOfferBackN` is not affected (the recursion and the given function
// are the same).
// Scaladoc of `tryOfferFrontN` (:468-477): "Attempts to enqueue the given elements at the front of
// the queue without semantically blocking. ... @param list the elements to be put at the front of
// the queue".
//
// Program: d <- Dequeue.unbounded[IO, Int]; d.offerBack(0); rest <- d.tryOfferFrontN(List(1, 2, 3));
// out <- d.tryTakeFrontN(None). Also `Dequeue.bounded(10)` and `tryOfferBackN` for comparison.
// Expected: rest = Nil, and out has 1, 2, 3 (in some order) before 0.
// Got: out = List(1, 0, 2, 3).
// The last line is REPRODUCED CE-0120 if both dequeues put 2 and 3 after 0.

import cats.effect.{IO, IOApp}
import cats.effect.std.Dequeue
import cats.syntax.all.*

object Repro extends IOApp.Simple:
  def scenario(name: String, mk: IO[Dequeue[IO, Int]]): IO[Boolean] =
    for
      d <- mk
      _ <- d.offerBack(0)
      rest <- d.tryOfferFrontN(List(1, 2, 3))
      out <- d.tryTakeFrontN(None)
      _ <- IO.println(s"$name: tryOfferFrontN(List(1, 2, 3)) after offerBack(0): rest=$rest, drain=$out")
      bad = rest.isEmpty && out != List(3, 2, 1, 0) && out.indexOf(0) < out.indexOf(3)
    yield bad

  def backN: IO[Unit] =
    for
      d <- Dequeue.unbounded[IO, Int]
      _ <- d.offerBack(0)
      rest <- d.tryOfferBackN(List(1, 2, 3))
      out <- d.tryTakeFrontN(None)
      _ <- IO.println(s"unbounded: tryOfferBackN(List(1, 2, 3)) after offerBack(0): rest=$rest, drain=$out (as documented)")
    yield ()

  def run: IO[Unit] =
    for
      a <- scenario("unbounded", Dequeue.unbounded[IO, Int])
      b <- scenario("bounded(10)", Dequeue.bounded[IO, Int](10))
      _ <- backN
      _ <- IO.println(if a && b then "REPRODUCED CE-0120" else "NOT REPRODUCED CE-0120")
    yield ()
