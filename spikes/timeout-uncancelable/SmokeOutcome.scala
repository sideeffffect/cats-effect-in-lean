//> using scala 3.3.7
//> using dep org.typelevel::cats-effect-testkit:3.7.1
import cats.effect.*
import cats.effect.testkit.TestControl
import cats.effect.unsafe.implicits.global
import cats.syntax.all.*
import scala.concurrent.duration.*

// Batch 8.8, track N3 (review batch 27 C2): real-library smoke of the restated
// core.IO.timeoutTo.uncancelableNoFallback.pos: for d > 0, the result of
// IO.uncancelable(_ => body).timeoutTo(d, fallback) is an outcome of IO.uncancelable(_ => body)
// alone ("will return the source's outcome", IO.scala:833-835). Bodies: the Smoke.scala family,
// then `.as(v)` with a random v. One TestControl seed per timeout run; the source alone runs on
// the same seed and on 30 more seeds. Wrong timeoutTo's: always error, never runs the source
// (IO.pure(0)), never returns.
// Batch 8.9, track N4 (review batch 28 C2): the third part of .pos (plain input: no fatal error,
// no IOLocal) -- the timeoutTo run never ends with an exception other than the body's own errors
// ("other ..." results are counted). With the third argument "fatal", one wrong timeoutTo that
// always throws a fatal error (StackOverflowError) runs once at the end; a fatal error shuts the
// runtime down, so it runs last.
object SmokeOutcome {
  def res[A](prog: IO[A], seed: Int): String = {
    val s = Some(java.util.Base64.getEncoder.encodeToString(seed.toString.getBytes))
    try { val v = TestControl.executeEmbed(prog, seed = s).unsafeRunSync(); s"ok $v" }
    catch {
      case _: java.util.concurrent.CancellationException => "canceled"
      case _: TestControl.NonTerminationException => "blocked"
      case e: Smoke.Boom => s"err ${e.n}"
      case e: Throwable => s"other ${e.getClass.getSimpleName}"
    }
  }
  def wrong[A](kind: Int, fa: IO[A], d: FiniteDuration, fb: IO[A], zero: A): IO[A] = kind match {
    case 0 => IO.raiseError(Smoke.Boom(77))
    case 1 => IO.pure(zero)
    case _ => IO.never
  }
  def main(args: Array[String]): Unit = {
    val n = args.headOption.map(_.toInt).getOrElse(500)
    val base = args.lift(1).map(_.toInt).getOrElse(0)
    var runs = 0; var miss = 0; var other = 0; val wBreak = Array(0, 0, 0)
    for (i <- base until base + n) {
      val r = new Smoke.Rng(i.toLong * 2654435761L % 2147483648L + 12345)
      val depth = r.next(4)
      val seedBody = r.x
      val d = 1 + r.next(3)
      val v = 1 + r.next(1000)
      def src = IO.uncancelable(_ => Smoke.gen(new Smoke.Rng(seedBody), depth).as(v))
      val fb = IO(-1)
      val got = res(src.timeoutTo(d.millis, fb), i)
      val srcSet = (Seq(i) ++ (1 to 30).map(j => i * 31 + j + 1000000)).map(s => res(src, s)).toSet
      runs += 1
      if (got.startsWith("other")) { other += 1; println(s"OTHER run=$i d=$d got=$got") }
      if (!srcSet.contains(got)) { miss += 1; println(s"MISS run=$i d=$d got=$got src=$srcSet") }
      for (k <- 0 until 3) {
        val w = res(wrong(k, src, d.millis, fb, 0), i)
        if (!srcSet.contains(w)) wBreak(k) += 1
      }
    }
    println(s"runs $n base $base: d>0 $runs runs, $miss results not among the source-alone results, $other fatal or other exceptions; wrong (error, no source, never) break ${wBreak.mkString(", ")}")
    if (args.lift(2).contains("fatal")) {
      val wf: IO[Int] = IO.uncancelable(_ => IO.delay[Int](throw new StackOverflowError("wrong timeoutTo")))
      val got = try { res(wf, 0) } catch { case t: Throwable => s"thrown ${t.getClass.getSimpleName}" }
      println(s"wrong timeoutTo always fatal: $got (a break: not among the source-alone results, a fatal error)")
    }
  }
}
