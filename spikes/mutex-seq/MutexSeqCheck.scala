//> using scala 3.3.7
//> using dep org.typelevel::cats-effect:3.7.1
//> using dep org.typelevel::cats-effect-testkit:3.7.1

// Phase 8 batch 8.3, track P2: real-library check of the proven statement
// `std.Mutex.lock.seqSpec` (Props/Phase7/Semaphore.lean `mutexSeqSpec`,
// Proofs/Phase8/MutexSeqSpec.lean `mutexSeqSpec_proven`).
//
// The model harness (`mutexSeqRoot ops`): `Mutex[IO].flatMap(m => script)`; one fiber runs the
// script; each op records `(tag, answer)`:
//   lock       = m.lock.use(_ => IO.unit)                      tag 7, answer ()
//   lockNested = m.lock.use(_ => m.lock.use(_ => IO.unit))     tag 8 (never recorded: it deadlocks)
// Statement: the recorded trace is one `(7, ())` per leading `lock`, and the run ends
// `Succeeded(())` if the script has only `lock`s, else it blocks (the nested lock waits forever,
// Mutex.scala:41-42) -- for every schedule.
// Scripts: all scripts of length 0..8 over {lock, lockNested} (511 scripts).
// Schedules: (1) a FIFO executor (pick 0); (2) TestControl with random seeds; (3) the default
// multi-threaded runtime (blocked = no result within 2 s; Succeeded must come first).
//
// Last line: `CHECK OK mutexSeqSpec` when every run meets the statement.

import cats.effect.*
import cats.effect.std.Mutex
import cats.effect.testkit.TestControl
import cats.effect.unsafe.{IORuntime, IORuntimeConfig, Scheduler}
import cats.syntax.all.*
import scala.collection.mutable
import scala.concurrent.ExecutionContext
import scala.concurrent.duration.*

object MutexSeqCheck extends IOApp.Simple:

  enum Op:
    case Lock, LockNested

  /** The script on a new mutex; `rec` gets the recorded entries. */
  def prog(ops: List[Op], rec: mutable.ListBuffer[(Int, Unit)]): IO[Unit] =
    Mutex[IO].flatMap { m =>
      ops.traverse_ {
        case Op.Lock => m.lock.use(_ => IO.unit).flatMap(u => IO(rec += ((7, u))).void)
        case Op.LockNested => m.lock.use(_ => m.lock.use(_ => IO.unit)).flatMap(u => IO(rec += ((8, u))).void)
      }
    }

  /** The specification: the leading `lock` count, and `true` if the script blocks. */
  def spec(ops: List[Op]): (List[(Int, Unit)], Boolean) =
    val k = ops.takeWhile(_ == Op.Lock).length
    (List.fill(k)((7, ())), k < ops.length)

  /** Run `io` on a one-thread FIFO executor. `None`: blocked (nothing ready) or out of steps. */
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

  def scripts(n: Int): List[List[Op]] =
    (0 to n).toList.flatMap(len => List.fill(len)(Op.values.toList).sequence)

  val run: IO[Unit] =
    val all = scripts(8)
    var bad = 0
    // (1) FIFO
    var okFifo = 0
    all.foreach { ops =>
      val rec = mutable.ListBuffer.empty[(Int, Unit)]
      val (res, idle) = fifo(prog(ops, rec))
      val (t, blocks) = spec(ops)
      val ok =
        rec.toList == t && (if blocks then res.isEmpty && idle else res == Some(Right(())))
      if ok then okFifo += 1 else { bad += 1; println(s"FIFO FAIL $ops: rec=${rec.toList} res=$res idle=$idle") }
    }
    println(s"FIFO: $okFifo/${all.length} meet the statement")
    // (2) TestControl, random seeds
    val seeds = 1 to 4
    val tc = all.flatMap(ops => seeds.map(s => (ops, s))).traverse { case (ops, seed) =>
      val rec = mutable.ListBuffer.empty[(Int, Unit)]
      val (t, blocks) = spec(ops)
      TestControl.execute(prog(ops, rec), seed = Some(java.util.Base64.getEncoder.encodeToString(seed.toString.getBytes))).flatMap { ctl =>
        ctl.tickAll >> ctl.results.map { r =>
          val ok = rec.toList == t && (if blocks then r.isEmpty else r == Some(Outcome.succeeded[cats.Id, Throwable, Unit](())))
          if !ok then println(s"TC FAIL seed $seed $ops: rec=${rec.toList} res=$r")
          ok
        }
      }
    }
    // (3) the default runtime
    val real = all.traverse { ops =>
      val rec = mutable.ListBuffer.empty[(Int, Unit)]
      val (t, blocks) = spec(ops)
      prog(ops, rec).timeout(if blocks then 200.millis else 5.seconds).attempt.map { r =>
        val ok = (if blocks then r.left.exists(_.isInstanceOf[java.util.concurrent.TimeoutException])
                  else r == Right(())) && rec.toList == t
        if !ok then println(s"REAL FAIL $ops: rec=${rec.toList} res=$r")
        ok
      }
    }
    for
      tcRes <- tc
      _ <- IO.println(s"TestControl (${seeds.length} seeds): ${tcRes.count(identity)}/${tcRes.length} meet the statement")
      realRes <- real
      _ <- IO.println(s"default runtime: ${realRes.count(identity)}/${realRes.length} meet the statement")
      allOk = bad == 0 && tcRes.forall(identity) && realRes.forall(identity)
      _ <- IO.println(if allOk then "CHECK OK mutexSeqSpec" else "CHECK FAILED mutexSeqSpec")
    yield ()
