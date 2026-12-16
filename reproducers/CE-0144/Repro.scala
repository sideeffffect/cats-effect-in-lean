//> using scala 3.3.7
//> using dep org.typelevel::cats-effect:3.7.1

// CE-0144: a non-fatal exception thrown by the function of an IOLocal operation (`update`,
// `modify`, a lens getter or setter) leaves the IOFiber run loop. The fiber never completes:
// `attempt`, `handleError`, `guarantee`, `onCancel`, `timeout` and `cancel` do not help, and
// `unsafeRunSync` waits forever.
//
// IOLocal#update(f) is `IO.Local(state => (set(state, f(getOrDefault(state))), ()))`
// (IOLocal.scala:170-171). The run loop runs a `Local` with no `try`
// (IOFiber.scala:1058-1063: `val (nextLocalState, value) = cur.f(localState)`), unlike every
// other place where it calls user code (`Delay`, `Map`, `FlatMap`, ... : `try { ... } catch {
// case t if UnsafeNonFatal(t) => ... }`, for example IOFiber.scala:280-286). The exception goes
// up to `WorkerThread.run` (`catch { case t if UnsafeNonFatal(t) => pool.reportFailure(t) }`),
// which reports it and drops the fiber. A `timeout` around it also hangs: the timer wins, and
// `f.cancel` waits for a fiber that never finishes.
//
// Twins (each raises the exception as an error, so `attempt` gives Left(Boom)):
//   Ref[IO].update(f), and `local.get.flatMap(a => local.set(f(a)))`.
//
// Scenarios (default runtime; a fiber that does not finish in 3 seconds counts as hung):
//   (A) IOLocal(0).flatMap(_.update(_ => throw Boom())).attempt         -> hangs
//   (B) IOLocal(0).flatMap(_.modify(_ => throw Boom())).attempt         -> hangs
//   (C) lens getter throws, then .get                                   -> hangs
//   (D) (A) under .timeout(1.second).attempt                            -> hangs
//   (E) (A) with .guarantee(finalizer): the finalizer never runs        -> hangs, fin = false
//   (T1) twin Ref.update(f).attempt                                     -> Left(Boom)
//   (T2) twin local.get.flatMap(a => local.set(f(a))).attempt           -> Left(Boom)
// REPRODUCED if (A)-(E) hang and both twins give Left(Boom).

import cats.effect.*
import cats.effect.unsafe.implicits.global
import scala.concurrent.Await
import scala.concurrent.duration.*

object Repro {
  final case class Boom() extends RuntimeException("boom")
  def thrower(a: Int): Int = throw Boom()

  def runFor[A](io: IO[A]): Option[A] =
    try Some(Await.result(io.unsafeToFuture(), 3.seconds))
    catch { case _: java.util.concurrent.TimeoutException => None }

  def main(args: Array[String]): Unit = {
    // The worker thread reports the escaped exception (stack trace on stderr); silence it.
    System.setErr(new java.io.PrintStream(new java.io.OutputStream { def write(b: Int): Unit = () }))
    val a = runFor(IOLocal(0).flatMap(_.update(thrower)).attempt)
    val b = runFor(IOLocal(0).flatMap(_.modify[Int](x => (thrower(x), 1))).attempt)
    val c = runFor(IOLocal(0).flatMap(_.lens[Int](thrower)(s => _ => s).get).attempt)
    val d = runFor(IOLocal(0).flatMap(_.update(thrower)).timeout(1.second).attempt)
    val finRan = new java.util.concurrent.atomic.AtomicBoolean(false)
    val e = runFor(IOLocal(0).flatMap(_.update(thrower)).guarantee(IO(finRan.set(true))).attempt)
    val t1 = runFor(IO.ref(0).flatMap(_.update(thrower)).attempt)
    val t2 = runFor(IOLocal(0).flatMap(l => l.get.flatMap(x => l.set(thrower(x)))).attempt)
    println(s"(A) update throws:            ${a.fold("hung")(_.toString)}")
    println(s"(B) modify throws:            ${b.fold("hung")(_.toString)}")
    println(s"(C) lens getter throws:       ${c.fold("hung")(_.toString)}")
    println(s"(D) update under timeout(1s): ${d.fold("hung")(_.toString)}")
    println(s"(E) update with guarantee:    ${e.fold("hung")(_.toString)}, finalizer ran = ${finRan.get}")
    println(s"(T1) twin Ref.update:         ${t1.fold("hung")(_.toString)}")
    println(s"(T2) twin get.flatMap(set):   ${t2.fold("hung")(_.toString)}")
    val hung = List(a, b, c, d, e).forall(_.isEmpty) && !finRan.get
    val twinsOk = List(t1, t2).forall(_.contains(Left(Boom())))
    println(if (hung && twinsOk) "REPRODUCED CE-0144" else "NOT REPRODUCED CE-0144")
    sys.exit(0)
  }
}
