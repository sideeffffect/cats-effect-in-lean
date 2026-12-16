//> using scala 3.3.7
//> using dep org.typelevel::cats-effect:3.7.1
//> using dep org.typelevel::cats-effect-testkit:3.7.1

// Track N8 probe 2: Dequeue.bounded(0) and PQueue.bounded(0) under the three
// zero-capacity tests that commit 78138221d1 added for Queue.synchronous
// (QueueSuite.scala:65-135 at v3.7.1). TestControl for the fifo test.

import cats.effect.*
import cats.effect.std.*
import cats.effect.testkit.TestControl
import cats.effect.unsafe.implicits.global
import cats.syntax.all.*
import scala.concurrent.duration.*

object Probe2 {
  trait Q { def offer(i: Int): IO[Unit]; def take: IO[Int]; def tryTake: IO[Option[Int]] }
  val mk: List[(String, IO[Q])] = List(
    "Queue.synchronous" -> Queue.synchronous[IO, Int].map(q => new Q { def offer(i: Int) = q.offer(i); def take = q.take; def tryTake = q.tryTake }),
    "Dequeue.bounded(0)" -> Dequeue.bounded[IO, Int](0).map(q => new Q { def offer(i: Int) = q.offer(i); def take = q.take; def tryTake = q.tryTake }),
    "PQueue.bounded(0)" -> PQueue.bounded[IO, Int](0).map(q => new Q { def offer(i: Int) = q.offer(i); def take = q.take; def tryTake = q.tryTake }))

  def fifo(mkq: IO[Q]): IO[List[Int]] = for {
    q <- mkq
    _ <- 0.until(5).toList.traverse_(i => (IO.sleep(i.second) *> q.offer(i)).start)
    _ <- IO.sleep(5.seconds)
    r <- q.take.replicateA(5)
  } yield r

  // canceled taker during exchange: lose the value? (real runtime, 2000 rounds)
  def loseOffer(mkq: IO[Q]): IO[(Int, Int)] = {
    val one = for {
      q <- mkq
      latch <- CountDownLatch[IO](2)
      done <- IO.ref(false)
      _ <- (latch.release *> latch.await *> q.offer(1)).guarantee(done.set(true)).start
      taker <- (latch.release *> latch.await *> q.take).start
      _ <- latch.await
      _ <- taker.cancel
      oc <- taker.join
      bad <- if (oc.isCanceled) done.get.flatMap(b => if (b) q.tryTake.map(o => if (o.isDefined) (1, 0) else (0, 1)) else q.take.timeout(1.second).as((0, 0)).handleError(_ => (0, 1))) else IO.pure((0, 0))
    } yield bad
    one.replicateA(2000).map(l => (l.map(_._1).sum, l.map(_._2).sum))
  }

  // canceled offerer with simultaneous take: both block?
  def loseTaker(mkq: IO[Q]): IO[Int] = {
    val one = for {
      q <- mkq
      l1 <- IO.deferred[Unit]
      offerer <- IO.uncancelable(p => l1.complete(()) >> p(q.offer(1))).start
      _ <- l1.get
      taker <- IO.both(q.take, offerer.cancel).start
      r <- IO.race(taker.joinWithNever, q.offer(2).delayBy(200.millis)).timeout(2.seconds).as(0).handleError(_ => 1)
    } yield r
    one.replicateA(200).map(_.sum)
  }

  def fifo1(mkq: IO[Q]): IO[List[Int]] = for {
    q <- mkq
    _ <- q.offer(-1)
    _ <- 0.until(5).toList.traverse_(i => (IO.sleep(i.second) *> q.offer(i)).start)
    _ <- IO.sleep(5.seconds)
    r <- q.take.replicateA(6)
  } yield r
  val mk1: List[(String, IO[Q])] = List(
    "Queue.bounded(1)" -> Queue.bounded[IO, Int](1).map(q => new Q { def offer(i: Int) = q.offer(i); def take = q.take; def tryTake = q.tryTake }),
    "Dequeue.bounded(1)" -> Dequeue.bounded[IO, Int](1).map(q => new Q { def offer(i: Int) = q.offer(i); def take = q.take; def tryTake = q.tryTake }))

  def main(args: Array[String]): Unit = {
    mk1.foreach { case (n, m) => println(s"Z1b fifo $n -> " + TestControl.executeEmbed(fifo1(m)).attempt.unsafeRunSync()) }
    mk.foreach { case (n, m) =>
      val f = TestControl.executeEmbed(fifo(m)).attempt.unsafeRunSync()
      println(s"Z1 fifo $n -> $f")
    }
    mk.foreach { case (n, m) => println(s"Z2 loseOffer $n (offerDoneValueInQueue, lost)=" + loseOffer(m).unsafeRunSync()) }
    mk.foreach { case (n, m) => println(s"Z3 loseTaker $n hang=" + loseTaker(m).unsafeRunSync()) }
  }
}
