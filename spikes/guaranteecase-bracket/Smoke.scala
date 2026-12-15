//> using scala 3.3.7
//> using dep org.typelevel::cats-effect-testkit:3.7.1
import cats.effect.*
import cats.effect.kernel.Outcome
import cats.effect.testkit.TestControl
import cats.syntax.all.*
import scala.concurrent.duration.*

// Track N smoke of the Scaladoc equivalence IO.scala:516-518 on the real library:
//   io.guaranteeCase(f) <-> IO.unit.bracketCase(_ => io)((_, e) => f(e))
// Random single-fiber programs (no start), an outcome-dependent f, optional outside cancel.
object Smoke {
  case class Boom(n: Int) extends RuntimeException(s"boom$n")
  final class Rng(var x: Long) {
    def next(m: Int): Int = { x = (x * 1103515245L + 12345L) % 2147483648L; ((x / 65536) % m).toInt }
  }
  type Log = java.util.concurrent.atomic.AtomicReference[Vector[String]]
  def gen(r: Rng, d: Int, log: Log): IO[Int] = {
    def leaf: IO[Int] = r.next(6) match {
      case 0 => IO.pure(1)
      case 1 => IO.raiseError(Boom(7))
      case 2 => IO.canceled.as(2)
      case 3 => IO.cede.as(3)
      case 4 => IO.sleep(2.seconds).as(4)
      case _ => val v = r.next(3); IO { log.updateAndGet(_ :+ s"e$v"); 10 + v }
    }
    if (d == 0) leaf
    else r.next(8) match {
      case 0 | 1 => leaf
      case 2 => val a = gen(r, d - 1, log); val b = gen(r, d - 1, log); a.onCancel(b.void)
      case 3 => val a = gen(r, d - 1, log); IO.uncancelable(_ => a)
      case 4 => val a = gen(r, d - 1, log); val p = r.next(2); IO.uncancelable(poll => if (p == 0) poll(a) else a)
      case 5 => val a = gen(r, d - 1, log); a.attempt.map(_.fold(_ => 5, identity))
      case 6 => val a = gen(r, d - 1, log); val b = gen(r, d - 1, log); a.handleErrorWith(_ => b)
      case _ => val a = gen(r, d - 1, log); val b = gen(r, d - 1, log); a.flatMap(_ => b)
    }
  }
  def run(seed: Long, side: Int, cancelAt: Int): (String, Vector[String]) = {
    import cats.effect.unsafe.implicits.global
    val log: Log = new java.util.concurrent.atomic.AtomicReference(Vector.empty[String])
    val prog = IO.unit.flatMap { _ =>
      val r = new Rng(seed * 2654435761L + 17)
      val io = gen(r, 3, log)
      val p = gen(r, 3, log)
      val throwOnCanc = r.next(5) == 0
      def f(oc: Outcome[IO, Throwable, Int]): IO[Unit] = {
        val tag = oc match { case Outcome.Canceled() => "C"; case Outcome.Errored(e) => s"E:${e.getMessage}"; case Outcome.Succeeded(_) => "S" }
        // the call itself has the effect (as in the Lean harness): emit at call time
        if (throwOnCanc && tag == "C") throw Boom(4)
        log.updateAndGet(_ :+ s"f$tag")
        p.void
      }
      val side0 = side match {
        case 0 => io.guaranteeCase(f)
        case 1 => IO.unit.bracketCase(_ => io)((_, e) => f(e))
        case _ => IO.unit.bracketCase(_ => io)((_, _) => f(Outcome.canceled)) // wrong function
      }
      val run = if (cancelAt < 0) side0.start.flatMap(_.join)
                else side0.start.flatMap(fib => IO.sleep(cancelAt.seconds) *> fib.cancel *> fib.join)
      run.flatMap(oc => IO((oc.toString, log.get)))
    }
    TestControl.executeEmbed(prog, seed = Some(java.util.Base64.getEncoder.encodeToString("12345".getBytes))).unsafeRunSync()
  }
  def main(args: Array[String]): Unit = {
    val n = args.headOption.map(_.toInt).getOrElse(2000)
    val base = args.lift(1).map(_.toLong).getOrElse(0L)
    var same = 0; var diff = 0; var shown = 0
    var wrongDiff = 0
    for (s <- base until base + n; c <- List(-1, 0, 1, 2, 3)) {
      val a = run(s, 0, c); val b = run(s, 1, c)
      if (a == b) same += 1 else { diff += 1; if (shown < 5) { shown += 1; println(s"DIFF seed $s cancelAt $c:\n  gc=$a\n  bc=$b") } }
      if (s % 10 == 0 && run(s, 2, c) != a) wrongDiff += 1
    }
    println(s"same $same diff $diff; wrong function differs in $wrongDiff of ${n / 10 * 5} checked")
  }
}
