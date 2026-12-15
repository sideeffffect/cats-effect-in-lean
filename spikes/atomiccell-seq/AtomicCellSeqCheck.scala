//> using scala 3.3.7
//> using dep org.typelevel::cats-effect:3.7.1
//> using dep org.typelevel::cats-effect-testkit:3.7.1

// Phase 8 batch 8.4, track P3: real-library check of the proven statement
// `std.AtomicCell.seqSpec` (Props/Phase7/AtomicCell.lean `acSeqSpec`,
// Proofs/Phase8/ACSeqSpec.lean `acSeqSpec_proven`).
//
// The model harness (`seqProg k fac (.nat init) ops`): the factory (`of(init)`, or `empty` with
// `M.empty = init`), then one fiber runs the script; each op runs under `attempt` and records
// its answer. Ops (`i`): 0 get, 1 set(n), 2 modify(f), 3 evalModify(f), 4 update(f),
// 5 evalUpdate(f), 6 getAndUpdate(f), 7 evalGetAndUpdate(f), 8 updateAndGet(f),
// 9 evalUpdateAndGet(f), 10 getAndSet(n). Functions (`BH`): `+n` (modify: `a => (a + n, a)`),
// raise `bErr`; effects `effFn j n md`: record a marker, cede `j` times, then succeed (`md = 0`:
// `a + n`; `md = 1`: `(a + n, a)` for evalModify) or raise `bErr` (`md = 2`). At the end `get`.
// Statement (`seqSpec`): the records are those of a sequential cell, and the run ends
// `Succeeded(final value)` -- for every schedule.
// `k = 0`: `AtomicCell[IO].of` / `.empty` (AsyncImpl). `k = 1`: `AtomicCell.concurrent`
// (ConcurrentImpl; `private[effect]`, the `of` of an `F` that is `Concurrent` but not `Async`,
// `AtomicCell.scala:133-139`; `empty` is `of(M.empty)`, `:148-149`), as in difftest/Interp.scala.
// Scripts: all scripts of length 0..3 over 15 ops and of length 0..2 over all 25 ops, for
// k in 0..1, fac in 0..1, init in {0, 5}.
// Schedules: (1) a FIFO executor; (2) TestControl with 2 seeds; (3) the default runtime, 64
// scripts at a time.
//
// Last line: `CHECK OK acSeqSpec` when every run meets the statement.

package cats.effect.accheck

import cats.Monoid
import cats.effect.*
import cats.effect.std.AtomicCell
import cats.effect.testkit.TestControl
import cats.effect.unsafe.{IORuntime, IORuntimeConfig, Scheduler}
import cats.syntax.all.*
import cats.effect.syntax.all.*
import scala.collection.mutable
import scala.concurrent.ExecutionContext
import scala.concurrent.duration.*

object BErr extends RuntimeException("bErr")

enum Fn:
  case Add(n: Long)
  case Raise
  case Eff(j: Int, n: Long, md: Int)

final case class Op(i: Int, n: Long = 0, f: Fn = Fn.Raise)

enum Rec:
  case Mark
  case Ans(r: Either[Throwable, Any])

object AtomicCellSeqCheck extends IOApp.Simple:

  type Buf = mutable.ListBuffer[Rec]

  def cell(k: Int, fac: Int, init: Long): IO[AtomicCell[IO, Long]] =
    if k == 0 then
      if fac == 0 then AtomicCell[IO].of(init)
      else AtomicCell[IO].empty[Long](using Monoid.instance(init, _ + _), IO.asyncForIO)
    else AtomicCell.concurrent[IO, Long](init)

  def pureF(f: Fn): Long => Long = f match
    case Fn.Add(n) => a => a + n
    case _ => _ => throw BErr

  def effF(f: Fn, rec: Buf, a: Long): IO[(Long, Long)] = f match
    case Fn.Eff(j, n, md) =>
      IO(rec += Rec.Mark) >> IO.cede.replicateA_(j) >>
        (if md == 2 then IO.raiseError(BErr) else IO.pure((a + n, a)))
    case _ => IO.raiseError(new IllegalStateException("not an effect"))

  def opIO(c: AtomicCell[IO, Long], o: Op, rec: Buf): IO[Any] = o.i match
    case 0 => c.get
    case 1 => c.set(o.n)
    case 2 => c.modify(a => (pureF(o.f)(a), a))
    case 3 => c.evalModify(a => effF(o.f, rec, a))
    case 4 => c.update(pureF(o.f))
    case 5 => c.evalUpdate(a => effF(o.f, rec, a).map(_._1))
    case 6 => c.getAndUpdate(pureF(o.f))
    case 7 => c.evalGetAndUpdate(a => effF(o.f, rec, a).map(_._1))
    case 8 => c.updateAndGet(pureF(o.f))
    case 9 => c.evalUpdateAndGet(a => effF(o.f, rec, a).map(_._1))
    case _ => c.getAndSet(o.n)

  def prog(k: Int, fac: Int, init: Long, ops: List[Op], rec: Buf): IO[Long] =
    cell(k, fac, init).flatMap { c =>
      ops.traverse_(o => opIO(c, o, rec).attempt.flatMap(r => IO(rec += Rec.Ans(r.map(norm))))) >> c.get
    }

  def norm(x: Any): Any = x match
    case () => ()
    case l: Long => l
    case other => other

  /** `seqSpec`: the records and the final value. */
  def spec(init: Long, ops: List[Op]): (List[Rec], Long) =
    var a = init
    val out = mutable.ListBuffer.empty[Rec]
    def ok(x: Any) = out += Rec.Ans(Right(x))
    def er() = out += Rec.Ans(Left(BErr))
    ops.foreach { o =>
      (o.i, o.f) match
        case (0, _) => ok(a)
        case (1, _) => ok(()); a = o.n
        case (10, _) => ok(a); a = o.n
        case (i, Fn.Raise) => er()
        case (2, Fn.Add(n)) => ok(a); a = a + n
        case (4, Fn.Add(n)) => ok(()); a = a + n
        case (6, Fn.Add(n)) => ok(a); a = a + n
        case (8, Fn.Add(n)) => ok(a + n); a = a + n
        case (i, Fn.Eff(_, n, md)) =>
          out += Rec.Mark
          if md == 2 then er()
          else
            i match
              case 3 => ok(a)
              case 5 => ok(())
              case 7 => ok(a)
              case _ => ok(a + n)
            a = a + n
        case _ => sys.error(s"out of domain: $o")
    }
    (out.toList, a)

  def fifo[A](io: IO[A], maxSteps: Int = 1000000): Option[Either[Throwable, A]] =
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
    res

  // the 25 ops of the domain (n = 1 or 2; effects with j in 0..2)
  val allOps: List[Op] =
    List(Op(0), Op(1, 2), Op(10, 1)) ++
      List(2, 4, 6, 8).flatMap(i => List(Op(i, f = Fn.Add(1)), Op(i, f = Fn.Raise))) ++
      List(Op(3, f = Fn.Eff(0, 1, 1)), Op(3, f = Fn.Eff(2, 2, 1))) ++
      List(3, 5, 7, 9).flatMap(i => List(Op(i, f = Fn.Eff(1, 1, 2)))) ++
      List(5, 7, 9).flatMap(i => List(Op(i, f = Fn.Eff(0, 1, 0)), Op(i, f = Fn.Eff(2, 2, 0))))

  val someOps: List[Op] =
    List(Op(0), Op(1, 2), Op(10, 1), Op(2, f = Fn.Add(1)), Op(2, f = Fn.Raise), Op(4, f = Fn.Add(2)),
      Op(6, f = Fn.Add(1)), Op(8, f = Fn.Add(1)), Op(8, f = Fn.Raise), Op(3, f = Fn.Eff(1, 1, 1)),
      Op(3, f = Fn.Eff(0, 1, 2)), Op(5, f = Fn.Eff(2, 2, 0)), Op(7, f = Fn.Eff(0, 1, 0)),
      Op(9, f = Fn.Eff(1, 1, 2)), Op(9, f = Fn.Eff(1, 3, 0)))

  def scripts(ops: List[Op], n: Int): List[List[Op]] =
    (0 to n).toList.flatMap(len => List.fill(len)(ops).sequence)

  val run: IO[Unit] =
    val ss = (scripts(someOps, 3) ++ scripts(allOps, 2)).distinct
    val cases = for k <- List(0, 1); fac <- List(0, 1); init <- List(0L, 5L); ops <- ss yield (k, fac, init, ops)
    var bad = 0
    var okFifo = 0
    cases.foreach { case (k, fac, init, ops) =>
      val rec: Buf = mutable.ListBuffer.empty
      val res = fifo(prog(k, fac, init, ops, rec))
      val (t, fin) = spec(init, ops)
      val ok = rec.toList == t && res == Some(Right(fin))
      if ok then okFifo += 1 else { bad += 1; if bad < 20 then println(s"FIFO FAIL k=$k fac=$fac init=$init $ops: rec=${rec.toList} spec=$t res=$res fin=$fin") }
    }
    println(s"FIFO: $okFifo/${cases.length} meet the statement")
    val seeds = 1 to 2
    val tc = cases.flatMap(c => seeds.map(s => (c, s))).traverse { case ((k, fac, init, ops), seed) =>
      val rec: Buf = mutable.ListBuffer.empty
      val (t, fin) = spec(init, ops)
      TestControl.execute(prog(k, fac, init, ops, rec), seed = Some(java.util.Base64.getEncoder.encodeToString(seed.toString.getBytes))).flatMap { ctl =>
        ctl.tickAll >> ctl.results.map { r =>
          val ok = rec.toList == t && r == Some(Outcome.succeeded[cats.Id, Throwable, Long](fin))
          if !ok then println(s"TC FAIL seed $seed k=$k fac=$fac init=$init $ops: rec=${rec.toList} spec=$t res=$r")
          ok
        }
      }
    }
    val real = cases.parTraverseN(64) { case (k, fac, init, ops) =>
      val rec: Buf = mutable.ListBuffer.empty
      val (t, fin) = spec(init, ops)
      prog(k, fac, init, ops, rec).timeout(5.seconds).attempt.map { r =>
        val ok = r == Right(fin) && rec.toList == t
        if !ok then println(s"REAL FAIL k=$k fac=$fac init=$init $ops: rec=${rec.toList} spec=$t res=$r")
        ok
      }
    }
    for
      tcRes <- tc
      _ <- IO.println(s"TestControl (${seeds.length} seeds): ${tcRes.count(identity)}/${tcRes.length} meet the statement")
      realRes <- real
      _ <- IO.println(s"default runtime: ${realRes.count(identity)}/${realRes.length} meet the statement")
      allOk = bad == 0 && tcRes.forall(identity) && realRes.forall(identity)
      _ <- IO.println(if allOk then "CHECK OK acSeqSpec" else "CHECK FAILED acSeqSpec")
    yield ()
