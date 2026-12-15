//> using scala 3.3.7
//> using dep org.typelevel::cats-effect-testkit:3.7.1

// CE-0142: `parTraverseN` returns the error of a failed task before the canceled sibling
// tasks have run their finalizers. `parTraverseN_` and the self-cancel path of `parTraverseN`
// wait for them.
//
// GenConcurrent.scala at v3.7.1: the failed task's `guaranteeCase` finalizer runs
// `result.complete(oc) <* cancelAll(Some(e))` (:197-203). `cancelAll` (:154-164) completes the
// result of each sibling with `Errored(e)` and only then cancels the sibling (`fiber.cancel`).
// The caller waits in `results.flatMap(_.sequence)` (:245); the completion wakes it, `embed`
// raises `e`, and `parTraverseN` returns while the sibling is still running its finalizer.
// Commit a127f71f5b put `cancelAll(Some(e))` in place of `cancelAll(Some(e)).start` with the
// comment "we can't fire-and-forget this one because final results don't block on cancelation".
//
// Scenarios (TestControl, virtual time), with task 1 = IO.never.onCancel(sleep(1 s) *> set flag)
// and task 2 = sleep(10 ms) *> raise(Boom); `n = 2`:
//   (A) parTraverseN_(2)(List(1, 2))(task): flag when the call returns.
//   (B) parTraverseN(2)(List(1, 2))(task):  flag when the call returns.
//   (C) parTraverseN as (B), task 2 = sleep(10 ms) *> IO.canceled (self-cancel), flag after join.
// The last line is REPRODUCED CE-0142 if (A) and (C) see the finalizer done and (B) does not.

package cats.effect.repro0142 {

import cats.effect.*
import cats.effect.testkit.TestControl
import cats.syntax.all.*
import scala.concurrent.duration.*

object Repro {
  val id = "CE-0142"
  case object Boom extends RuntimeException("boom")

  def task(fin: Ref[IO, Boolean], selfCancel: Boolean)(i: Int): IO[Unit] =
    if (i == 1) IO.never[Unit].onCancel(IO.sleep(1.second) *> fin.set(true))
    else IO.sleep(10.millis) *> (if (selfCancel) IO.canceled else IO.raiseError(Boom))

  // (outcome of the traversal, finalizer of task 1 done when the traversal returned)
  def scenario(kind: Char): IO[(String, Boolean)] =
    IO.ref(false).flatMap { fin =>
      val run: IO[Unit] = kind match {
        case 'A' => IO.parTraverseN_(2)(List(1, 2))(task(fin, false))
        case 'B' => IO.parTraverseN(2)(List(1, 2))(task(fin, false)).void
        case _ => IO.parTraverseN(2)(List(1, 2))(task(fin, true)).void
      }
      run.start.flatMap(_.join).flatMap(oc => fin.get.map(b => (oc.toString, b)))
    }

  def main(args: Array[String]): Unit = {
    import cats.effect.unsafe.implicits.global
    val results = List('A', 'B', 'C').map { k =>
      val r = TestControl.executeEmbed(scenario(k)).unsafeRunSync()
      println(s"($k) outcome=${r._1} siblingFinalizerDone=${r._2}")
      r._2
    }
    val List(a, b, c) = results: @unchecked
    println(s"A=$a B=$b C=$c")
    println(if (a && !b && c) s"REPRODUCED $id" else s"NOT REPRODUCED $id")
  }
}

}
