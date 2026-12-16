//> using scala 3.3.7
//> using dep org.typelevel::cats-effect:3.7.1
//> using dep org.typelevel::cats-effect-testkit:3.7.1
//> using options -deprecation:false -Wconf:cat=deprecation:s

// Track N9 probe (ninth search round): Hotswap#swap under concurrency (H), the Mutex tests of
// MutexSuite.scala run on the documented twin Semaphore(1).permit (M), CyclicBarrier and
// CountDownLatch cancel cases (B). TestControl (random seed per run) and the default runtime.

import cats.effect.*
import cats.effect.std.*
import cats.effect.testkit.TestControl
import cats.effect.unsafe.implicits.global
import cats.syntax.all.*
import scala.concurrent.duration.*

object Probe {
  def tc[A](io: IO[A]): Either[String, A] =
    TestControl.executeEmbed(io.timeout(1.hour)).attempt.unsafeRunSync().leftMap(e => e.getClass.getSimpleName)
  def rt[A](io: IO[A]): Either[String, A] =
    io.timeout(10.seconds).attempt.unsafeRunSync().leftMap(e => e.getClass.getSimpleName)
  def count[A](n: Int)(f: => Either[String, A]): Map[String, Int] =
    List.fill(n)(f).groupBy(_.toString).view.mapValues(_.size).toMap

  // H1: two fibers swap r1 and r2 at the same time. Each must get back the R it allocated.
  // Result: (swap1 result, swap2 result).
  def h1(d: FiniteDuration): IO[(Int, Int)] =
    Hotswap.create[IO, Int].use { hs =>
      (hs.swap(Resource.make(IO.sleep(d).as(1))(_ => IO.unit)),
       hs.swap(Resource.make(IO.sleep(d).as(2))(_ => IO.unit))).parTupled
    }
  // H2: one fiber swaps r1 while another clears. swap must return 1 (it allocated 1).
  def h2(d: FiniteDuration): IO[Int] =
    Hotswap.create[IO, Int].use { hs =>
      (hs.swap(Resource.make(IO.sleep(d).as(1))(_ => IO.unit)), IO.sleep(d) *> hs.clear).parTupled.map(_._1)
    }
  // H3: twin in v3.6 style: the R that swap allocated (record it in the acquire).
  def h3(d: FiniteDuration): IO[(Int, Int, Int, Int)] =
    Hotswap.create[IO, Int].use { hs =>
      IO.ref(List.empty[Int]).flatMap { got =>
        def r(i: Int) = Resource.make(IO.sleep(d) *> got.update(i :: _).as(i))(_ => IO.unit)
        (hs.swap(r(1)), hs.swap(r(2))).parTupled.flatMap { case (a, b) =>
          got.get.map(g => (a, b, g.last, g.head))
        }
      }
    }

  // M1: MutexSuite.scala:188-209 "preserve waiters order (FIFO) on a non-race cancellation".
  trait L { def lock: Resource[IO, Unit] }
  val mutex: IO[L] = Mutex[IO].map(m => new L { def lock = m.lock })
  val sem1: IO[L] = Semaphore[IO](1).map(s => new L { def lock = s.permit })
  def m1(mk: IO[L]): IO[List[Int]] = {
    val numbers = List.range(1, 10)
    (mk, IO.ref(List.empty[Int])).flatMapN { (m, ref) =>
      for {
        f1 <- m.lock.allocated
        (_, f1Release) = f1
        f2 <- m.lock.use_.start
        _ <- IO.sleep(1.millis)
        t <- numbers.parTraverse_(i => IO.sleep(i.millis) >> m.lock.surround(ref.update(i :: _))).start
        _ <- IO.sleep(100.millis)
        _ <- f2.cancel
        _ <- f1Release
        _ <- t.join
        r <- ref.get
      } yield r.reverse
    }
  }
  // M2: "gracefully handle canceled waiters" (MutexSuite.scala:122-133)
  def m2(mk: IO[L]): IO[Unit] = mk.flatMap { m =>
    m.lock.surround(for {
      f <- m.lock.useForever.start
      _ <- IO.sleep(1.second)
      _ <- f.cancel
    } yield ())
  }
  // M3: "handle multiple concurrent cancels during release" (MutexSuite.scala:164-185), 200 rounds
  def m3(mk: IO[L]): IO[Unit] = mk.flatMap { m =>
    val task = for {
      f1 <- m.lock.allocated
      (_, f1Release) = f1
      f2 <- m.lock.use_.start
      _ <- IO.sleep(5.millis)
      f3 <- m.lock.use_.start
      _ <- IO.sleep(5.millis)
      f4 <- m.lock.use_.start
      _ <- IO.sleep(5.millis)
      _ <- (f1Release, f2.cancel, f3.cancel).parTupled
      _ <- f4.join
    } yield ()
    task.replicateA_(200)
  }
  // M4: "handle cancelled acquire" (MutexSuite.scala:145-161), 300 rounds
  def m4(mk: IO[L]): IO[Unit] = mk.flatMap { m =>
    val short = m.lock.use(_ => IO.sleep(5.millis))
    val long = m.lock.use(_ => IO.sleep(20.millis))
    IO.race(IO.race(short, short), IO.race(long, long)).flatMap(_ => m.lock.use_).replicateA_(300)
  }

  def main(args: Array[String]): Unit = {
    val n = if (args.nonEmpty) args(0).toInt else 50
    println(s"H1 tc: ${count(n)(tc(h1(1.millis)))}")
    println(s"H1 rt: ${count(n)(rt(h1(10.millis)))}")
    println(s"H2 tc: ${count(n)(tc(h2(1.millis)))}")
    println(s"H2 rt: ${count(n)(rt(h2(10.millis)))}")
    println(s"H3 tc: ${count(n)(tc(h3(1.millis)))}")
    val fifo = List.range(1, 10)
    for ((name, mk) <- List("Mutex" -> mutex, "Semaphore(1)" -> sem1)) {
      println(s"M1 $name tc FIFO: ${count(n)(tc(m1(mk)).map(_ == fifo))}")
      println(s"M2 $name tc: ${count(n)(tc(m2(mk)))}")
      println(s"M3 $name rt: ${count(3)(rt(m3(mk)))}")
      println(s"M4 $name rt: ${count(3)(rt(m4(mk)))}")
    }
  }
}
