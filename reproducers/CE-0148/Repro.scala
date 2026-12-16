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
// The test (k offerers; the CE test has k = 5, the Lean refutation `dqZeroFifo_refuted` has k = 4):
// offerer i sleeps i, then offers i; the root sleeps 10, then takes k times. For k = 4 and k = 5:
//   (A) Dequeue.bounded(0), TestControl, 20 runs (random TestControl seeds)  -> not [0, ..., k-1]
//   (B) Dequeue.bounded(0), default runtime, 50 ms steps, 20 runs            -> not [0, ..., k-1]
//   (T) twin: Queue.bounded(0) (= synchronous), the same as (A) and (B)       -> [0, ..., k-1]
//   (P) info only: PQueue.bounded(0) (the same code shape; priority order, not FIFO)
// Info only: k = 2 and k = 3 on Dequeue.bounded(0) (both runtimes).
// REPRODUCED if, for k = 4 and for k = 5, (A) and (B) each break the order in at least one run
// and (T) never does.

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

  /** The CE test with `k` offerers and step `d`. */
  def fifoTest(mk: IO[Q], k: Int, d: FiniteDuration): IO[List[Int]] = for {
    q <- mk
    _ <- 0.until(k).toList.traverse_(i => (IO.sleep(d * i.toLong) *> q.offer(i)).start)
    _ <- IO.sleep(d * 10)
    r <- q.take.replicateA(k)
  } yield r

  def fifo(k: Int): List[Int] = 0.until(k).toList

  /** 20 TestControl runs: (number of runs not in FIFO order, the distinct results). */
  def ticked(mk: IO[Q], k: Int): (Int, List[List[Int]]) = {
    val rs = List.fill(20)(TestControl.executeEmbed(fifoTest(mk, k, 1.millis)).unsafeRunSync())
    (rs.count(_ != fifo(k)), rs.distinct)
  }

  /** 20 runs on the default runtime: (number of runs not in FIFO order, the distinct results). */
  def real(mk: IO[Q], k: Int): (Int, List[List[Int]]) = {
    val rs = List.fill(20)(fifoTest(mk, k, 50.millis).timeout(10.seconds).unsafeRunSync())
    (rs.count(_ != fifo(k)), rs.distinct)
  }

  def one(k: Int): Boolean = {
    val a = ticked(dequeue0, k)
    println(s"k = $k (A) Dequeue.bounded(0), TestControl: ${a._1}/20 runs not FIFO; results ${a._2}")
    val b = real(dequeue0, k)
    println(s"k = $k (B) Dequeue.bounded(0), default runtime: ${b._1}/20 runs not FIFO; results ${b._2}")
    val ta = ticked(queue0, k)
    println(s"k = $k (T) Queue.bounded(0), TestControl: ${ta._1}/20 runs not FIFO; results ${ta._2}")
    val tb = real(queue0, k)
    println(s"k = $k (T) Queue.bounded(0), default runtime: ${tb._1}/20 runs not FIFO; results ${tb._2}")
    val p = ticked(pqueue0, k)
    println(s"k = $k (P) info: PQueue.bounded(0), TestControl: results ${p._2}")
    a._1 > 0 && b._1 > 0 && ta._1 == 0 && tb._1 == 0
  }

  /** Info only: fewer offerers (k = 2, 3), Dequeue.bounded(0). */
  def small(k: Int): Unit = {
    val a = ticked(dequeue0, k)
    val b = real(dequeue0, k)
    println(s"k = $k info: Dequeue.bounded(0), TestControl ${a._1}/20 not FIFO ${a._2}; default runtime ${b._1}/20 not FIFO ${b._2}")
  }

  def main(args: Array[String]): Unit = {
    small(2)
    small(3)
    val ok4 = one(4)
    val ok5 = one(5)
    println(if (ok4 && ok5) "REPRODUCED CE-0148" else "NOT REPRODUCED CE-0148")
  }
}
