//> using scala 3.3.7
//> using dep org.typelevel::cats-effect-testkit:3.7.1

// CE-0121: a canceled `tryTakeN` of `Dequeue` or `PQueue` removes elements and loses them.
//
// `Dequeue#tryTakeFrontN` / `tryTakeBackN` (std/.../Dequeue.scala at v3.7.1, :316-317, :346-347)
// call `_tryTakeN` (:359-377): a loop `_tryTake flatMap { case Some(a) => loop(i + 1, limit, a ::
// acc) ... }` with no mask. `PQueue#tryTakeN` (PQueue.scala:233-234) calls
// `QueueSource.tryTakeN(maxN, tryTake)` (QueueSource.scala:61-77), the same loop. If the fiber is
// canceled between two steps, the elements in `acc` have left the queue and are never returned.
// Twin: `Queue.bounded[IO](c)` with 1 < c < 65534 is a `BoundedAsyncQueue` (Queue.scala:74-90);
// its `tryTakeN` is one `F.delay` (:700-705): no element is lost. Other `Queue`s use the same
// unmasked loop (no override: `UnboundedAsyncQueue` :871, `BoundedQueue` for other capacities):
// `Queue.unbounded[IO]` also loses elements (part of the verdict since review batch 20, C6: the
// Lean refutation of std.Queue.noLossTakeN uses it); `Queue.bounded(70000)` (capacity >= 65534,
// so the `Concurrent` `BoundedQueue`, Queue.scala:86-87) uses the same loop and is printed (it
// loses elements too), not part of the verdict.
// Promise: issue #2920 (maintainers, closed 2022): "`take` must have the property such that it
// either does not remove the element, or it removes the element *and returns it*, even when
// canceled ... Without this property, it is possible in rare race conditions to cancel a `take`
// and lose data."; undisputed invariant "no lost element".
//
// Program (each structure, 20 trials): fill with N = 200000 elements; start a fiber that runs
// `IO.uncancelable(poll => poll(q.tryTakeN(None)).flatMap(l => got.set(l.size)))` (the atomic
// pattern of QueueSuite); wait until the queue starts to shrink; cancel the fiber; count
// `lost = N - got - size`.
// A baseline run without cancel checks the measure (N - got - size = 0).
// Expected: lost = 0 in every trial. Got: lost > 0 for Dequeue, PQueue, Queue.unbounded; 0 for
// Queue.bounded(N).
// The last line is REPRODUCED CE-0121 if each Dequeue, PQueue and Queue.unbounded loses elements in
// some trial and Queue.bounded(N) never does.

import cats.effect.{IO, IOApp, Ref}
import cats.effect.std.{Dequeue, PQueue, Queue}
import cats.syntax.all.*

object Repro extends IOApp.Simple:
  val N = 60000 // < 65534: Queue.bounded(N) for IO is the BoundedAsyncQueue (Queue.scala:77-80)
  val Trials = 20

  final case class Q(offer: Int => IO[Unit], tryTakeN: IO[List[Int]], size: IO[Int])

  def waitShrink(q: Q): IO[Unit] =
    q.size.flatMap(s => if s < N then IO.unit else IO.cede >> waitShrink(q))

  def trial(mk: IO[Q]): IO[Int] =
    for
      q <- mk
      _ <- (0 until N).toList.traverse_(q.offer)
      got <- Ref[IO].of(0)
      f <- IO.uncancelable(poll => poll(q.tryTakeN).flatMap(l => got.set(l.size))).start
      _ <- waitShrink(q)
      _ <- f.cancel
      g <- got.get
      s <- q.size
    yield N - g - s

  // no cancel: N - got - size must be 0 (checks the measure)
  def baseline(mk: IO[Q]): IO[Int] =
    for
      q <- mk
      _ <- (0 until N).toList.traverse_(q.offer)
      l <- q.tryTakeN
      s <- q.size
    yield N - l.size - s

  def scenario(name: String, mk: IO[Q]): IO[Int] =
    baseline(mk).flatMap(b => IO.println(s"$name: baseline without cancel N - got - size = $b")) >>
    (1 to Trials).toList.traverse(_ => trial(mk)).flatMap { ls =>
      val bad = ls.count(_ > 0)
      IO.println(s"$name: trials with lost elements $bad/$Trials, lost per trial $ls").as(bad)
    }

  def dq(d: Dequeue[IO, Int]) = Q(d.offerBack, d.tryTakeFrontN(None), d.size)
  def pq(p: PQueue[IO, Int]) = Q(p.offer, p.tryTakeN(None), p.size)
  def qu(p: Queue[IO, Int]) = Q(p.offer, p.tryTakeN(None), p.size)

  def run: IO[Unit] =
    for
      a <- scenario("Dequeue.unbounded", Dequeue.unbounded[IO, Int].map(dq))
      b <- scenario("Dequeue.bounded(N)", Dequeue.bounded[IO, Int](N).map(dq))
      c <- scenario("PQueue.unbounded", PQueue.unbounded[IO, Int].map(pq))
      d <- scenario("PQueue.bounded(N)", PQueue.bounded[IO, Int](N).map(pq))
      f <- scenario("Queue.bounded(N) (twin, BoundedAsyncQueue)", Queue.bounded[IO, Int](N).map(qu))
      e <- scenario("Queue.unbounded (also affected)", Queue.unbounded[IO, Int].map(qu))
      _ <- scenario("Queue.bounded(70000) (BoundedQueue, Concurrent family)", Queue.bounded[IO, Int](70000).map(qu))
      ok = a > 0 && b > 0 && c > 0 && d > 0 && e > 0 && f == 0
      _ <- IO.println(if ok then "REPRODUCED CE-0121" else "NOT REPRODUCED CE-0121")
    yield ()
