//> using scala 3.3.7
//> using dep org.typelevel::cats-effect:3.7.1
//> using dep org.typelevel::cats-effect-testkit:3.7.1

// CE-0148: `Dequeue.bounded(0)` does not keep the order of waiting offerers. It fails the test
// "respect fifo order with zero capacity" that Cats Effect runs on `Queue.bounded(0)`
// (tests/shared/src/test/scala/cats/effect/std/QueueSuite.scala:155-167, added in commit
// 78138221d1 "Reimplemented `Queue.synchronous` to resolve fifo issues"). `Dequeue extends Queue`
// (std/shared/src/main/scala/cats/effect/std/Dequeue.scala:27), and `DequeueSuite` has no such test.
//
// `Queue.bounded(0)` is `Queue.synchronous` (Queue.scala:74-91). `Dequeue.bounded(0)` is a
// `BoundedDequeue` with capacity 0 (Dequeue.scala:71-73). Its `_take` (Dequeue.scala:200-240): when
// the queue has an element and offerers wait, the taker takes the element and releases the next
// offerer (:208-212). No taker waits now, and size < 0 is false (:163), so the released offerer
// goes back to the END of the offerer queue (:180). The next taker releases a later offerer first.
//
// The test (k = 5): offerer i sleeps i, then offers i; the root sleeps 10, then takes 5 times.
//   (A) Dequeue.bounded(0), TestControl, 20 runs (random TestControl seeds)  -> not [0, 1, 2, 3, 4]
//   (B) Dequeue.bounded(0), default runtime, 50 ms steps                     -> not [0, 1, 2, 3, 4]
//   (T) twin: Queue.bounded(0) (= synchronous), the same as (A) and (B)       -> [0, 1, 2, 3, 4]
//   (P) info only: PQueue.bounded(0) (the same code shape; priority order, not FIFO)
// REPRODUCED if (A) and (B) break the order in at least one run and (T) never does.

import cats.effect.*
import cats.effect.std.{Dequeue, PQueue, Queue}
import cats.effect.testkit.TestControl
import cats.effect.unsafe.implicits.global
import cats.syntax.all.*
import scala.concurrent.duration.*

object Repro {
  final case class Q(offer: Int => IO[Unit], take: IO[Int])

  val dequeue0: IO[Q] = Dequeue.bounded[IO, Int](0).map(q => Q(q.offer, q.take))
  val queue0: IO[Q] = Queue.bounded[IO, Int](0).map(q => Q(q.offer, q.take))
  val pqueue0: IO[Q] = PQueue.bounded[IO, Int](0).map(q => Q(q.offer, q.take))

  /** The CE test with step `d`. */
  def fifoTest(mk: IO[Q], d: FiniteDuration): IO[List[Int]] = for {
    q <- mk
    _ <- 0.until(5).toList.traverse_(i => (IO.sleep(d * i.toLong) *> q.offer(i)).start)
    _ <- IO.sleep(d * 10)
    r <- q.take.replicateA(5)
  } yield r

  val fifo: List[Int] = List(0, 1, 2, 3, 4)

  /** 20 TestControl runs: (number of runs not in FIFO order, the distinct results). */
  def ticked(mk: IO[Q]): (Int, List[List[Int]]) = {
    val rs = List.fill(20)(TestControl.executeEmbed(fifoTest(mk, 1.millis)).unsafeRunSync())
    (rs.count(_ != fifo), rs.distinct)
  }

  def real(mk: IO[Q]): List[Int] =
    fifoTest(mk, 50.millis).timeout(10.seconds).unsafeRunSync()

  def main(args: Array[String]): Unit = {
    val a = ticked(dequeue0)
    println(s"(A) Dequeue.bounded(0), TestControl: ${a._1}/20 runs not FIFO; results ${a._2}")
    val b = real(dequeue0)
    println(s"(B) Dequeue.bounded(0), default runtime: $b")
    val ta = ticked(queue0)
    println(s"(T) Queue.bounded(0), TestControl: ${ta._1}/20 runs not FIFO; results ${ta._2}")
    val tb = real(queue0)
    println(s"(T) Queue.bounded(0), default runtime: $tb")
    val p = ticked(pqueue0)
    println(s"(P) info: PQueue.bounded(0), TestControl: results ${p._2}")
    val ok = a._1 > 0 && b != fifo && ta._1 == 0 && tb == fifo
    println(if (ok) "REPRODUCED CE-0148" else "NOT REPRODUCED CE-0148")
  }
}
