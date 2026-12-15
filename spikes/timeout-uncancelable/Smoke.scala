//> using scala 3.3.7
//> using dep org.typelevel::cats-effect-testkit:3.7.1
import cats.effect.*
import cats.effect.testkit.TestControl
import cats.effect.unsafe.implicits.global
import cats.syntax.all.*
import scala.concurrent.duration.*
import java.util.concurrent.atomic.AtomicInteger

// Track N2 smoke of core.IO.timeoutTo.uncancelableNoFallback(.pos) on the real library:
// IO.uncancelable(_ => body).timeoutTo(d, fallback) with a random body (the tosmoke family),
// d in 0..3 ms, one TestControl seed per run. Counts runs where the fallback ran, per d class,
// and the same for a wrong timeoutTo (fallback without f.cancel *> f.join).
object Smoke {
  case class Boom(n: Int) extends RuntimeException(s"boom$n")
  final class Rng(var x: Long) {
    def step(): Long = { x = (x * 1103515245L + 12345L) % 2147483648L; x }
    def next(m: Int): Int = { step(); ((x / 65536) % m).toInt }
  }
  def leaf(r: Rng): IO[Unit] = r.next(7) match {
    case 0 => IO.unit
    case 1 => IO.raiseError(Boom(5))
    case 2 => IO.canceled
    case 3 => IO.cede
    case 4 => IO.sleep((1 + r.next(6)).millis)
    case 5 => IO.never
    case _ => IO.cede >> IO.unit
  }
  def gen(r: Rng, d: Int): IO[Unit] =
    if (d == 0) leaf(r)
    else r.next(9) match {
      case 0 => val a = gen(r, d - 1); val b = gen(r, d - 1); a.onCancel(b.attempt.void)
      case 1 => gen(r, d - 1).attempt.void
      case 2 => gen(r, d - 1).start.void
      case 3 => val a = gen(r, d - 1); val b = gen(r, d - 1); IO.racePair(a, b).void
      case 4 => gen(r, d - 1) >> IO.sleep(2.millis)
      case 5 => gen(r, d - 1) >> IO.canceled
      case 6 => gen(r, d - 1) >> IO.unit
      case _ => leaf(r)
    }
  def wrongTimeoutTo[A](fa: IO[A], d: FiniteDuration, fb: IO[A]): IO[A] =
    IO.uncancelable { poll =>
      poll(IO.racePair(fa, IO.sleep(d))).flatMap {
        case Left((oc, f)) => f.cancel *> oc.embed(poll(IO.canceled) *> IO.never)
        case Right((f, _)) => f.cancel.start *> fb
      }
    }
  def run(body: IO[Unit], d: Int, seed: Int, wrong: Boolean): Boolean = {
    val token = new AtomicInteger(0)
    val src = IO.uncancelable(_ => body)
    val fb = IO(token.set(1))
    val prog = (if (wrong) wrongTimeoutTo(src, d.millis, fb) else src.timeoutTo(d.millis, fb)).attempt.void
    val s = Some(java.util.Base64.getEncoder.encodeToString(seed.toString.getBytes))
    try TestControl.executeEmbed(prog, seed = s).unsafeRunSync()
    catch { case _: Throwable => () }
    token.get == 1
  }
  def main(args: Array[String]): Unit = {
    val n = args.headOption.map(_.toInt).getOrElse(2000)
    val base = args.lift(1).map(_.toInt).getOrElse(0)
    var done0 = 0; var hit0 = 0; var donePos = 0; var hitPos = 0; var wrongPos = 0
    for (i <- base until base + n) {
      val r = new Rng(i.toLong * 2654435761L % 2147483648L + 12345)
      val depth = r.next(4)
      val seedBody = r.x
      val d = r.next(4)
      def body = gen(new Rng(seedBody), depth)
      val hit = run(body, d, i, wrong = false)
      if (d == 0) { done0 += 1; if (hit) hit0 += 1 }
      else {
        donePos += 1; if (hit) { hitPos += 1; println(s"VIOLATION d=$d run=$i") }
        if (run(body, d, i, wrong = true)) wrongPos += 1
      }
    }
    println(s"runs $n base $base: d=0 $done0 runs, fallback $hit0; d>0 $donePos runs, fallback $hitPos; wrong timeoutTo d>0 breaks $wrongPos")
  }
}
