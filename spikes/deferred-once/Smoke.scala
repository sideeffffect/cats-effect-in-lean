//> using scala 3.3.7
//> using dep org.typelevel::cats-effect-testkit:3.7.1
import cats.effect.*
import cats.effect.kernel.Deferred
import cats.effect.testkit.TestControl
import cats.syntax.all.*
import scala.concurrent.duration.*
import java.util.concurrent.ConcurrentLinkedQueue

// Batch 8.8 track N3, candidate D1, real-library smoke of core.IODeferred.completeOnceWakesAll
// (Props/Phase8/DeferredOnce.lean): one Deferred, a random script of getters (some canceled by
// the root after all starts) and completers, each in a started fiber; the root cancels the
// flagged getters and joins all. Claim: the run ends (no lost wake-up), exactly one complete
// returns true, every get returns the winner's value.
// Implementations: IO.deferred (IODeferred) and Deferred.unsafe[IO, Int] (the AsyncDeferred twin).
// Runtimes: TestControl (seeded) and the default runtime (real threads, 5 s limit per run).
object Smoke {
  final class Rng(var x: Long) {
    def next(m: Int): Int = { x = (x * 1103515245L + 12345L) % 2147483648L; ((x / 65536) % m).toInt }
  }
  sealed trait Act
  case class Getter(cancel: Boolean) extends Act
  case class Completer(v: Int) extends Act
  def script(r: Rng): List[Act] = {
    val n = 1 + r.next(6)
    val l = List.fill(n)(if (r.next(2) == 0) Getter(r.next(3) == 0) else Completer(1 + r.next(4)))
    if (l.exists(_.isInstanceOf[Completer])) l else l :+ Completer(1)
  }
  def prog(sc: List[Act], async: Boolean, log: ConcurrentLinkedQueue[String]): IO[Unit] =
    (if (async) IO(Deferred.unsafe[IO, Int]) else IO.deferred[Int]).flatMap { d =>
      sc.traverse {
        case Getter(c) => IO.unit.flatMap(_ => d.get).flatMap(a => IO(log.add(s"got $a"))).void.start.map(f => (f, c))
        case Completer(v) => d.complete(v).flatMap(b => IO(log.add(s"cmp $v $b"))).void.start.map(f => (f, false))
      }.flatMap { fs =>
        fs.filter(_._2).traverse_(_._1.cancel) *> fs.traverse_(_._1.join)
      }
    }
  def check(log: List[String], ended: Boolean): Option[String] = {
    val wins = log.collect { case s if s.startsWith("cmp ") && s.endsWith(" true") => s.split(" ")(1) }
    val gots = log.collect { case s if s.startsWith("got ") => s.split(" ")(1) }
    if (!ended) Some("did not end (lost wake-up?)")
    else if (wins.size != 1) Some(s"${wins.size} completes returned true")
    else if (gots.exists(_ != wins.head)) Some(s"get returned ${gots.mkString(",")} but the winner is ${wins.head}")
    else None
  }
  def runTC(sc: List[Act], async: Boolean, seed: Int): Option[String] = {
    import cats.effect.unsafe.implicits.global
    val log = new ConcurrentLinkedQueue[String]()
    val s = Some(java.util.Base64.getEncoder.encodeToString(seed.toString.getBytes))
    val ended = try { TestControl.executeEmbed(prog(sc, async, log), seed = s).unsafeRunSync(); true }
      catch { case _: TestControl.NonTerminationException => false }
    import scala.jdk.CollectionConverters.*
    check(log.asScala.toList, ended)
  }
  def runRT(sc: List[Act], async: Boolean): Option[String] = {
    import cats.effect.unsafe.implicits.global
    val log = new ConcurrentLinkedQueue[String]()
    val ended = prog(sc, async, log).timeout(5.seconds).attempt.unsafeRunSync().isRight
    import scala.jdk.CollectionConverters.*
    check(log.asScala.toList, ended)
  }
  def main(args: Array[String]): Unit = {
    val n = args.headOption.map(_.toInt).getOrElse(2000)
    val base = args.lift(1).map(_.toInt).getOrElse(0)
    val rtReps = args.lift(2).map(_.toInt).getOrElse(20)
    val viol = Array(0, 0, 0, 0); var shown = 0
    for (i <- base until base + n) {
      val sc = script(new Rng(i.toLong * 2654435761L % 2147483648L + 12345))
      val checks = List(
        () => runTC(sc, async = false, i), () => runTC(sc, async = true, i),
        () => (0 until rtReps).iterator.map(_ => runRT(sc, async = false)).collectFirst { case Some(m) => m },
        () => (0 until rtReps).iterator.map(_ => runRT(sc, async = true)).collectFirst { case Some(m) => m })
      for ((c, k) <- checks.zipWithIndex) c() match {
        case Some(m) => viol(k) += 1; if (shown < 10) { shown += 1; println(s"VIOLATION impl=${k % 2} rt=${k / 2} run=$i script=$sc: $m") }
        case None => ()
      }
    }
    println(s"runs $n base $base (default runtime x$rtReps): violations IODeferred/TestControl ${viol(0)}, AsyncDeferred/TestControl ${viol(1)}, IODeferred/runtime ${viol(2)}, AsyncDeferred/runtime ${viol(3)}")
  }
}
