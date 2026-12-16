//> using scala 3.3.7
//> using dep org.typelevel::cats-effect:3.7.1
//> using dep org.typelevel::cats-effect-testkit:3.7.1

// Track N7 probe (batch 8.12): IO finalizers that throw, user callbacks, timeout in a masked
// region, Dispatcher result futures after a cancel. Prints one line per scenario.
import cats.effect.*
import cats.effect.std.Dispatcher
import cats.effect.testkit.TestControl
import cats.effect.unsafe.IORuntime
import cats.syntax.all.*
import scala.concurrent.{Await, Future, Promise}
import scala.concurrent.duration.*
import java.util.concurrent.ConcurrentLinkedQueue

object Probe {
  final case class E(n: Int) extends RuntimeException(s"E$n")

  val reported = new ConcurrentLinkedQueue[Throwable]()
  given runtime: IORuntime = IORuntime.builder().setFailureReporter(t => { reported.add(t); () }).build()

  def tc[A](io: IO[A]): String =
    TestControl.execute(io).flatMap { c => c.tickAll *> c.results }.unsafeRunSync().toString

  def rep(): String = {
    val l = List.newBuilder[String]
    while (!reported.isEmpty) l += String.valueOf(reported.poll())
    l.result().mkString("[", ",", "]")
  }

  def real[A](name: String, io: IO[A]): Unit = {
    reported.clear()
    val r = io.attempt.timeout(3.seconds).attempt.unsafeRunSync()
    Thread.sleep(50)
    println(s"$name: $r reported=${rep()}")
  }

  def main(args: Array[String]): Unit = {
    // ---- 1. IO finalizers that throw or raise ----
    val finThrowErr: OutcomeIO[Int] => IO[Unit] = {
      case Outcome.Errored(_) => throw E(2)
      case _ => IO.unit
    }
    val finRaiseErr: OutcomeIO[Int] => IO[Unit] = {
      case Outcome.Errored(_) => IO.raiseError(E(2))
      case _ => IO.unit
    }
    real("F1 raise(E1).guaranteeCase(fin throws E2 on Errored)", IO.raiseError[Int](E(1)).guaranteeCase(finThrowErr))
    real("F2 raise(E1).guaranteeCase(fin raises E2 on Errored)", IO.raiseError[Int](E(1)).guaranteeCase(finRaiseErr))
    real("F2k OptionT kernel-style guaranteeCase via MonadCancel[IO] (same IO)", MonadCancel[IO, Throwable].guaranteeCase(IO.raiseError[Int](E(1)))(finThrowErr))
    real("F3 pure(1).guaranteeCase(throw on Succeeded).guaranteeCase(record)", IO.ref(List.empty[String]).flatMap { log =>
      IO.pure(1)
        .guaranteeCase { case Outcome.Succeeded(_) => throw E(3); case _ => IO.unit }
        .guaranteeCase(oc => log.update(_ :+ oc.toString))
        .attempt
        .flatMap(r => log.get.map(l => (r, l)))
    })
    real("F4 cancel: never.onCancel(a).onCancel(raise E4).onCancel(c)", IO.ref(List.empty[String]).flatMap { log =>
      IO.never[Unit]
        .onCancel(log.update(_ :+ "a"))
        .onCancel(IO.raiseError(E(4)))
        .onCancel(log.update(_ :+ "c"))
        .start
        .flatMap(f => IO.sleep(10.millis) *> f.cancel *> f.join)
        .flatMap(oc => log.get.map(l => (oc, l)))
    })
    real("F5 cancel: bracketCase release raises on Canceled, outer onCancel", IO.ref(List.empty[String]).flatMap { log =>
      IO.unit
        .bracketCase(_ => IO.never[Unit]) {
          case (_, Outcome.Canceled()) => log.update(_ :+ "rel") *> IO.raiseError(E(5))
          case _ => IO.unit
        }
        .onCancel(log.update(_ :+ "outer"))
        .start
        .flatMap(f => IO.sleep(10.millis) *> f.cancel *> f.join)
        .flatMap(oc => log.get.map(l => (oc, l)))
    })
    real("F6 onError(pf throws E6) on raise(E1)", IO.raiseError[Int](E(1)).onError { case _ => throw E(6) })
    real("F7 bracketCase release throws on Errored, use raises E1", IO.ref(List.empty[String]).flatMap { log =>
      IO.unit
        .bracketCase(_ => IO.raiseError[Int](E(1))) {
          case (_, Outcome.Errored(_)) => throw E(7)
          case _ => IO.unit
        }
        .guaranteeCase(oc => log.update(_ :+ oc.toString))
        .attempt
        .flatMap(r => log.get.map(l => (r, l)))
    })

    // ---- 2. async callbacks ----
    println("A1 async cb twice: " + tc(IO.async[Int](cb => IO { cb(Right(1)); cb(Right(2)); Some(IO.unit) })))
    println("A2 async cb in registration then Left: " + tc(IO.async[Int](cb => IO { cb(Right(1)); cb(Left(E(9))); None })))
    println("A3 async cb then registration raises: " + tc(IO.async[Int](cb => IO { cb(Right(1)) } *> IO.raiseError(E(10)))))
    println("A4 async cb null: " + tc(IO.async[Int](cb => IO { cb(null); None })))
    println("A5 async_ cb twice from inside: " + tc(IO.async_[Int](cb => { cb(Right(1)); cb(Right(2)) })))
    println("A6 async k throws after cb: " + tc(IO.async[Int](cb => { cb(Right(1)); throw E(11) })))
    println("A7 cb after cancel: " + tc(for {
      cbR <- IO.ref(Option.empty[Either[Throwable, Int] => Unit])
      fins <- IO.ref(0)
      f <- IO.async[Int](cb => cbR.set(Some(cb)).as(Some(fins.update(_ + 1)))).start
      _ <- IO.sleep(1.second)
      _ <- f.cancel
      cb <- cbR.get
      _ <- IO(cb.foreach(_(Right(5))))
      oc <- f.join
      n <- fins.get
    } yield (oc, n)))
    println("A8 cb arrives during finalizer get: " + tc(for {
      cbR <- IO.ref(Option.empty[Either[Throwable, Int] => Unit])
      f <- IO.cont(new Cont[IO, Int, Int] {
        def apply[G[_]](implicit G: MonadCancel[G, Throwable]) = { (resume, get, lift) =>
          G.uncancelable { poll =>
            lift(cbR.set(Some(resume))) *> G.onCancel(poll(get), G.void(get))
          }
        }
      }).start
      _ <- IO.sleep(1.second)
      cf <- f.cancel.start
      _ <- IO.sleep(1.second)
      cb <- cbR.get
      _ <- IO(cb.foreach(_(Right(5))))
      _ <- cf.join
      oc <- f.join
    } yield oc))
    println("A9 cont get twice: " + tc(IO.cont(new Cont[IO, Int, Int] {
      def apply[G[_]](implicit G: MonadCancel[G, Throwable]) = { (resume, get, lift) =>
        G.uncancelable { _ => lift(IO(resume(Right(3)))) *> G.map2(get, get)(_ + _) }
      }
    })))
    println("A10 fromFuture failed: " + tc(IO.fromFuture(IO.pure(Future.failed[Int](E(12))))))
    println("A11 fromFuture(IO(throw)): " + tc(IO.fromFuture[Int](IO(throw E(13)))))
    println("A12 fromFutureCancelable cancel runs fin: " + tc(IO.ref(0).flatMap { n =>
      IO.fromFutureCancelable(IO.pure((Promise[Int]().future, n.update(_ + 1))))
        .start.flatMap(f => IO.sleep(1.second) *> f.cancel *> f.join).flatMap(oc => n.get.map((oc, _)))
    }))

    // ---- 3. timeout / race in a masked region with a self-canceling source ----
    println("T0 uncancelable(canceled.as(1)): " + tc(IO.uncancelable(_ => IO.canceled.as(1))))
    println("T1 uncancelable(canceled.as(1).timeout(1s)): " + tc(IO.uncancelable(_ => IO.canceled.as(1).timeout(1.second))))
    println("T2 uncancelable(canceled.as(1).timeoutTo(1s, pure 2)): " + tc(IO.uncancelable(_ => IO.canceled.as(1).timeoutTo(1.second, IO.pure(2)))))
    println("T3 uncancelable(canceled.as(1).timeoutAndForget(1s)): " + tc(IO.uncancelable(_ => IO.canceled.as(1).timeoutAndForget(1.second))))
    println("T4 pure(0).guarantee(canceled.timeout(1s)): " + tc(IO.pure(0).guarantee(IO.canceled.timeout(1.second))))
    println("T5 uncancelable(raceOutcome(canceled, canceled)): " + tc(IO.uncancelable(_ => IO.canceled.raceOutcome(IO.canceled))))
    println("T6 uncancelable(race(canceled, canceled)) (rule 8): " + tc(IO.uncancelable(_ => IO.race(IO.canceled, IO.canceled))))
    println("T7 uncancelable(parTraverseN(2)(canceled at 1)): " + tc(IO.uncancelable(_ => IO.parTraverseN(2)(List(1, 2))(i => if (i == 1) IO.canceled.as(i) else IO.pure(i)))))

    // ---- 4. Dispatcher result Future after cancel ----
    def disp(name: String, par: Boolean)(body: Dispatcher[IO] => IO[String]): Unit = {
      val d = if (par) Dispatcher.parallel[IO](await = false) else Dispatcher.sequential[IO](await = false)
      val r = d.use(body).timeout(10.seconds).attempt.unsafeRunSync()
      println(s"$name: $r")
    }
    def await[A](f: Future[A]): String =
      try Await.result(f, 2.seconds).toString
      catch { case t: java.util.concurrent.TimeoutException => "PENDING"; case t: Throwable => s"failed($t)" }
    for (par <- List(true, false)) {
      val k = if (par) "parallel" else "sequential"
      disp(s"D1 $k: cancel a running never", par) { d =>
        IO {
          val (fut, cancel) = d.unsafeToFutureCancelable(IO.never[Int])
          Thread.sleep(200)
          val c = await(cancel())
          s"cancel=$c result=${await(fut)}"
        }
      }
      disp(s"D2 $k: cancel a running sleep, then sleep ends", par) { d =>
        IO {
          val (fut, cancel) = d.unsafeToFutureCancelable(IO.sleep(100.millis).as(1))
          Thread.sleep(20)
          val c = await(cancel())
          Thread.sleep(300)
          s"cancel=$c result=${await(fut)}"
        }
      }
      disp(s"D3 $k: self-cancel", par) { d =>
        IO {
          val fut = d.unsafeToFuture(IO.canceled.as(1))
          s"result=${await(fut)}"
        }
      }
      disp(s"D4 $k: cancel after completion", par) { d =>
        IO {
          val (fut, cancel) = d.unsafeToFutureCancelable(IO.pure(1))
          val r = await(fut)
          s"result=$r cancel=${await(cancel())} result2=${await(fut)}"
        }
      }
    }
    // IO twin
    {
      val (fut, cancel) = IO.never[Int].unsafeToFutureCancelable()
      Thread.sleep(200)
      val c = await(cancel())
      println(s"D0 IO#unsafeToFutureCancelable cancel=$c result=${await(fut)}")
    }
    println("DONE")
    System.exit(0)
  }
}
