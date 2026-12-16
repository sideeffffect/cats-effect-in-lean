//> using scala 3.3.7
//> using dep org.typelevel::cats-effect:3.7.1

// CE-0145: `Resource#allocatedCase` does not release an acquired resource when the next
// `flatMap` (or `map`) function throws. `allocated`, `Resource#attempt`, `Hotswap#swap` and the
// other combinators built on `allocatedCase` give the error, but the release of the acquired
// resource never runs.
//
// `allocatedCase` (kernel/shared/src/main/scala/cats/effect/kernel/Resource.scala:464-531), case
// `Allocate` with a `Frame(head, tail)` (`:507-510`):
//
//   poll(continue(head(b), tail, rel2))
//     .onCancel(rel(ExitCase.Canceled))
//     .onError { case e => rel(ExitCase.Errored(e)).handleError(_ => ()) }
//
// `head(b)` (the user's `flatMap` function) is evaluated as the argument of `continue`, before
// `onCancel` and `onError` exist. If it throws, the exception leaves the lambda of
// `resource(poll) flatMap { ... }`; the run loop turns it into an error, but the error handler
// with `rel` is not installed, so `rel` is never called. `Resource#map(f)` is
// `flatMap(a => Resource.pure(f(a)))` (`:396-397`): `f` runs in `head(b)` too.
//
// The Scaladoc of `allocated` (`:533-549`): "If the outer `F` fails or is interrupted,
// `allocated` guarantees that the finalizers will be called."
//
// Scenarios (default runtime; `rel` sets a flag):
//   (A) make(acq)(rel).flatMap(_ => throw Boom()).allocated.attempt          -> Left, rel not run
//   (B) make(acq)(rel).map(_ => throw Boom()).allocated.attempt              -> Left, rel not run
//   (C) make(acq)(rel).flatMap(_ => throw Boom()).attempt.use(IO.pure)       -> Left, rel not run
//   (D) Hotswap.create.use(_.swap(make(acq)(rel).flatMap(_ => throw ..)).attempt) -> Left, rel not run
//   (T1) twin: the same resource with use_                                   -> Left, rel run
//   (T2) twin: flatMap(_ => Resource.raiseError(Boom())).allocated            -> Left, rel run
// REPRODUCED if (A)-(D) do not run `rel` and both twins run it.

import cats.effect.*
import cats.effect.std.Hotswap
import cats.effect.unsafe.implicits.global

object Repro {
  final case class Boom() extends RuntimeException("boom")

  /** Runs `body` with a resource whose release sets the flag; returns (result, released). */
  def scenario[A](body: Resource[IO, Unit] => IO[A]): (A, Boolean) = {
    val prog = for {
      released <- IO.ref(false)
      res = Resource.make(IO.unit)(_ => released.set(true))
      a <- body(res)
      r <- released.get
    } yield (a, r)
    prog.unsafeRunSync()
  }

  def thrower[A](u: Unit): A = throw Boom()

  def show(label: String, r: (Either[Throwable, ?], Boolean)): Unit =
    println(f"$label%-34s ${r._1.left.map(_.getClass.getSimpleName)}, released = ${r._2}")

  def main(args: Array[String]): Unit = {
    val a = scenario(res => res.flatMap(thrower[Resource[IO, Unit]]).allocated.attempt)
    show("(A) flatMap throws, allocated:", a)
    val b = scenario(res => res.map(thrower[Int]).allocated.attempt)
    show("(B) map throws, allocated:", b)
    val c = scenario(res => res.flatMap(thrower[Resource[IO, Unit]]).attempt.use(IO.pure))
    show("(C) flatMap throws, attempt.use:", c)
    val d = scenario(res =>
      Hotswap.create[IO, Unit].use(hs => hs.swap(res.flatMap(thrower[Resource[IO, Unit]])).attempt))
    show("(D) flatMap throws, Hotswap.swap:", d)
    val t1 = scenario(res => res.flatMap(thrower[Resource[IO, Unit]]).use_.attempt)
    show("(T1) twin use_:", t1)
    val t2 = scenario(res =>
      res.flatMap(_ => Resource.raiseError[IO, Unit, Throwable](Boom())).allocated.attempt)
    show("(T2) twin raiseError, allocated:", t2)

    val leaks = List(a, b, c, d).forall { case (e, rel) => e.isLeft && !rel }
    val twins = List(t1, t2).forall { case (e, rel) => e.isLeft && rel }
    println(if (leaks && twins) "REPRODUCED CE-0145" else "NOT REPRODUCED CE-0145")
  }
}
