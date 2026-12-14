//> using scala 3.3.7
//> using dep org.typelevel::cats-effect:3.7.1
//> using dep org.typelevel::cats-effect-testkit:3.7.1

// Phase 8 batch 8.3, track P2: real-library check of the proven statement
// `std.Semaphore.seqSpec` (Props/Phase7/Semaphore.lean `semSeqSpec`,
// Proofs/Phase8/SemSeqSpec.lean `semSeqSpec_proven`).
//
// The model harness (`semSeqRoot k ops`): `Semaphore[IO](k).flatMap(s => script)`; one fiber runs
// the script; each op records `(tag, answer)`:
//   acq n    = s.acquireN(n)                  tag 1, ()
//   rel n    = s.releaseN(n)                  tag 2, ()
//   tryAcq n = s.tryAcquireN(n)               tag 3, Boolean
//   avail    = s.available                    tag 4, Long
//   count    = s.count                        tag 5, Long
//   permit   = s.permit.use(_ => s.available) tag 6, Long
// Statement (`semSpec`): the recorded answers are those of a sequential semaphore with `k`
// permits, and the run blocks exactly where an `acquireN`/`permit` lacks permits, else it ends
// `Succeeded(())` -- for every schedule.
// Scripts: all scripts of length 0..3 over the 12 ops (n in 0..2), for k in 0..2.
// Schedules: (1) a FIFO executor; (2) TestControl with 2 seeds; (3) the default runtime, 64 scripts at a time
// (blocked = no result within 200 ms).
//
// Last line: `CHECK OK semSeqSpec` when every run meets the statement.

import cats.effect.*
import cats.effect.std.Semaphore
import cats.effect.testkit.TestControl
import cats.effect.unsafe.{IORuntime, IORuntimeConfig, Scheduler}
import cats.syntax.all.*
import cats.effect.syntax.all.*
import scala.collection.mutable
import scala.concurrent.ExecutionContext
import scala.concurrent.duration.*

object SemSeqCheck extends IOApp.Simple:

  enum Op:
    case Acq(n: Long)
    case Rel(n: Long)
    case TryAcq(n: Long)
    case Avail, Count, Permit

  type Rec = mutable.ListBuffer[(Int, Any)]

  def prog(k: Long, ops: List[Op], rec: Rec): IO[Unit] =
    Semaphore[IO](k).flatMap { s =>
      def r(t: Int, x: Any): IO[Unit] = IO(rec += ((t, x))).void
      ops.traverse_ {
        case Op.Acq(n) => s.acquireN(n) >> r(1, ())
        case Op.Rel(n) => s.releaseN(n) >> r(2, ())
        case Op.TryAcq(n) => s.tryAcquireN(n).flatMap(b => r(3, b))
        case Op.Avail => s.available.flatMap(x => r(4, x))
        case Op.Count => s.count.flatMap(x => r(5, x))
        case Op.Permit => s.permit.use(_ => s.available).flatMap(x => r(6, x))
      }
    }

  /** `semSpec`: the answers, and `true` if the fiber blocks. */
  def spec(k: Long, ops: List[Op]): (List[(Int, Any)], Boolean) =
    var p = k
    val out = mutable.ListBuffer.empty[(Int, Any)]
    val it = ops.iterator
    while it.hasNext do
      it.next() match
        case Op.Acq(n) => if n <= p then { p -= n; out += ((1, ())) } else return (out.toList, true)
        case Op.Rel(n) => p += n; out += ((2, ()))
        case Op.TryAcq(n) => if n <= p then { p -= n; out += ((3, true)) } else out += ((3, false))
        case Op.Avail => out += ((4, p))
        case Op.Count => out += ((5, p))
        case Op.Permit => if 1 <= p then out += ((6, p - 1)) else return (out.toList, true)
    (out.toList, false)

  def fifo[A](io: IO[A], maxSteps: Int = 1000000): (Option[Either[Throwable, A]], Boolean) =
    val ready = mutable.ArrayDeque.empty[Runnable]
    val ec = new ExecutionContext:
      def execute(r: Runnable): Unit = ready.append(r)
      def reportFailure(t: Throwable): Unit = ()
    val sched = new Scheduler:
      def sleep(d: FiniteDuration, t: Runnable): Runnable = sys.error("no timers in this check")
      def nowMillis(): Long = 0L
      def monotonicNanos(): Long = 0L
    val rt = IORuntime(ec, ec, sched, () => (), IORuntimeConfig())
    var res: Option[Either[Throwable, A]] = None
    io.unsafeRunAsync(r => res = Some(r))(rt)
    var steps = 0
    while res.isEmpty && ready.nonEmpty && steps < maxSteps do
      ready.removeHead().run()
      steps += 1
    (res, ready.isEmpty)

  val allOps: List[Op] =
    List(0L, 1L, 2L).flatMap(n => List(Op.Acq(n), Op.Rel(n), Op.TryAcq(n))) ++ List(Op.Avail, Op.Count, Op.Permit)

  def scripts(n: Int): List[List[Op]] =
    (0 to n).toList.flatMap(len => List.fill(len)(allOps).sequence)

  val run: IO[Unit] =
    val cases = for k <- List(0L, 1L, 2L); ops <- scripts(3) yield (k, ops)
    var bad = 0
    var okFifo = 0
    cases.foreach { case (k, ops) =>
      val rec: Rec = mutable.ListBuffer.empty
      val (res, idle) = fifo(prog(k, ops, rec))
      val (t, blocks) = spec(k, ops)
      val ok = rec.toList == t && (if blocks then res.isEmpty && idle else res == Some(Right(())))
      if ok then okFifo += 1 else { bad += 1; if bad < 20 then println(s"FIFO FAIL k=$k $ops: rec=${rec.toList} spec=$t res=$res") }
    }
    println(s"FIFO: $okFifo/${cases.length} meet the statement")
    val seeds = 1 to 2
    val tc = cases.flatMap(c => seeds.map(s => (c, s))).traverse { case ((k, ops), seed) =>
      val rec: Rec = mutable.ListBuffer.empty
      val (t, blocks) = spec(k, ops)
      TestControl.execute(prog(k, ops, rec), seed = Some(java.util.Base64.getEncoder.encodeToString(seed.toString.getBytes))).flatMap { ctl =>
        ctl.tickAll >> ctl.results.map { r =>
          val ok = rec.toList == t && (if blocks then r.isEmpty else r == Some(Outcome.succeeded[cats.Id, Throwable, Unit](())))
          if !ok then println(s"TC FAIL seed $seed k=$k $ops: rec=${rec.toList} spec=$t res=$r")
          ok
        }
      }
    }
    val real = cases.parTraverseN(64) { case (k, ops) =>
      val rec: Rec = mutable.ListBuffer.empty
      val (t, blocks) = spec(k, ops)
      prog(k, ops, rec).timeout(if blocks then 200.millis else 5.seconds).attempt.map { r =>
        val ok = (if blocks then r.left.exists(_.isInstanceOf[java.util.concurrent.TimeoutException])
                  else r == Right(())) && rec.toList == t
        if !ok then println(s"REAL FAIL k=$k $ops: rec=${rec.toList} spec=$t res=$r")
        ok
      }
    }
    for
      tcRes <- tc
      _ <- IO.println(s"TestControl (${seeds.length} seeds): ${tcRes.count(identity)}/${tcRes.length} meet the statement")
      realRes <- real
      _ <- IO.println(s"default runtime: ${realRes.count(identity)}/${realRes.length} meet the statement")
      allOk = bad == 0 && tcRes.forall(identity) && realRes.forall(identity)
      _ <- IO.println(if allOk then "CHECK OK semSeqSpec" else "CHECK FAILED semSeqSpec")
    yield ()
