//> using scala 3.3.7
//> using dep org.typelevel::cats-effect:3.7.1
//> using dep org.typelevel::cats-effect-testkit:3.7.1

// Track N11, eleventh search round, second probe (not a reproducer).
// P1: parTraverseN vs parTraverseN_ (twins) when a task self-cancels or fails, masked and unmasked.
// L1: IOLocal#asLocal.local with a throwing f (CE-0144 path) vs a pure f.
// A1: AtomicCell#evalModify / modify with a throwing function vs one that raises: value and lock.
import cats.effect.*
import cats.effect.std.*
import cats.effect.testkit.TestControl
import cats.syntax.all.*
import cats.effect.unsafe.implicits.global
import scala.concurrent.duration.*

object Probe2 {
  final class E(m: String) extends RuntimeException(m) { override def toString = s"E($m)" }
  def p(n: String, v: Any) = println(s"$n: $v")

  // run under TestControl; a program that never ends gives Left(non-termination)
  def tc[A](io: IO[A]): String =
    TestControl.executeEmbed(io.timeout(10.seconds)).attempt.unsafeRunSync() match {
      case Right(a) => s"Succeeded($a)"
      case Left(t: java.util.concurrent.TimeoutException) => "HANGS (10 s timeout)"
      case Left(t) => s"$t"
    }
  def oc[A](io: IO[A]): String = tc(io.start.flatMap(_.join).map(_.fold("Canceled", e => s"Errored($e)", _ => "Succeeded")))

  def main(args: Array[String]): Unit = {
    val xs = List(1, 2, 3)
    val selfCancel: Int => IO[Int] = i => if (i == 2) IO.canceled.as(i) else IO.sleep(1.second).as(i)
    val fail: Int => IO[Int] = i => if (i == 2) IO.raiseError(new E("E")) else IO.sleep(1.second).as(i)

    p("P1a parTraverseN, a task self-cancels", oc(IO.parTraverseN(2)(xs)(selfCancel)))
    p("P1b parTraverseN_, a task self-cancels", oc(IO.parTraverseN_(2)(xs)(selfCancel)))
    p("P1c parTraverse, a task self-cancels", oc(xs.parTraverse(selfCancel)))
    p("P1d parTraverse_, a task self-cancels", oc(xs.parTraverse_(selfCancel)))
    p("P1e masked parTraverseN, a task self-cancels", oc(IO.uncancelable(_ => IO.parTraverseN(2)(xs)(selfCancel))))
    p("P1f masked parTraverseN_, a task self-cancels", oc(IO.uncancelable(_ => IO.parTraverseN_(2)(xs)(selfCancel))))
    p("P1g masked parTraverse, a task self-cancels", oc(IO.uncancelable(_ => xs.parTraverse(selfCancel))))
    p("P1h masked parTraverse_, a task self-cancels", oc(IO.uncancelable(_ => xs.parTraverse_(selfCancel))))
    p("P1i parTraverseN, a task fails", oc(IO.parTraverseN(2)(xs)(fail)))
    p("P1j parTraverseN_, a task fails", oc(IO.parTraverseN_(2)(xs)(fail)))
    // f throws vs raises (Scaladoc: "The f function is run as part of running the action")
    val thr: Int => IO[Int] = i => if (i == 2) throw new E("T") else IO.sleep(1.second).as(i)
    p("P1k parTraverseN, f throws", oc(IO.parTraverseN(2)(xs)(thr)))
    p("P1l parTraverseN_, f throws", oc(IO.parTraverseN_(2)(xs)(thr)))

    // L1: IOLocal#asLocal
    p("L1a asLocal.local, pure f", tc(IOLocal(1).flatMap { l =>
      l.asLocal.local(l.get)(_ + 1).flatMap(in => l.get.map(out => (in, out)))
    }))
    p("L1b asLocal.local, f throws", tc(IOLocal(1).flatMap { l =>
      l.asLocal.local(l.get)(_ => throw new E("L")).attempt
    }))
    p("L1c asLocal[IO].local, f throws", tc(IOLocal(1).flatMap { l =>
      l.asLocal[IO].local(l.get)(_ => throw new E("L")).attempt
    }))
    p("L1d asLocal.local, f throws, guarantee", tc(IOLocal(1).flatMap { l =>
      l.asLocal.local(l.get)(_ => throw new E("L")).guarantee(IO.unit).attempt
    }))

    // A1: AtomicCell (the async impl; AtomicCell.concurrent is private[effect])
    for ((n, mk) <- List("async" -> AtomicCell[IO].of(0))) {
      p(s"A1a $n modify throws", tc(mk.flatMap { c =>
        c.modify[Int](_ => throw new E("M")).attempt.flatMap(r => c.get.flatMap(v => c.set(5) *> c.get.map(v2 => (r, v, v2))))
      }))
      p(s"A1b $n evalModify throws", tc(mk.flatMap { c =>
        c.evalModify[Int](_ => throw new E("M")).attempt.flatMap(r => c.get.flatMap(v => c.set(5) *> c.get.map(v2 => (r, v, v2))))
      }))
      p(s"A1c $n evalModify raises", tc(mk.flatMap { c =>
        c.evalModify[Int](_ => IO.raiseError(new E("M"))).attempt.flatMap(r => c.get.flatMap(v => c.set(5) *> c.get.map(v2 => (r, v, v2))))
      }))
      p(s"A1d $n evalUpdate throws", tc(mk.flatMap { c =>
        c.evalUpdate(_ => throw new E("M")).attempt.flatMap(r => c.get.flatMap(v => c.set(5) *> c.get.map(v2 => (r, v, v2))))
      }))
    }
  }
}
