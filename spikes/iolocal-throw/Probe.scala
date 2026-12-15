//> using scala 3.3.7
//> using dep org.typelevel::cats-effect:3.7.1
import cats.effect.*
import cats.effect.unsafe.implicits.global
import scala.concurrent.duration.*

// Batch 8.9, track N4: what happens when the function of an IOLocal operation throws a
// non-fatal exception? IO.Local runs `cur.f(localState)` with no try (IOFiber.scala:1058-1063).
object Probe {
  final case class Boom() extends RuntimeException("boom")
  def run(name: String, io: IO[Any]): Unit = {
    val r = try {
      io.attempt.timeout(2.seconds).attempt.unsafeRunSync() match {
        case Left(e) => s"outer error ${e.getClass.getSimpleName}"
        case Right(x) => s"result $x"
      }
    } catch { case t: Throwable => s"thrown ${t.getClass.getSimpleName}" }
    println(s"$name: $r")
  }
  def main(args: Array[String]): Unit = {
    run("delay throws (control)", IO.delay[Int](throw Boom()))
    run("update throws", IOLocal(0).flatMap(_.update(_ => throw Boom())))
    run("modify throws", IOLocal(0).flatMap(_.modify[Int](_ => throw Boom())))
    run("lens getter throws", IOLocal(0).flatMap(_.lens[Int](_ => throw Boom())(a => b => a).get))
    run("map after update throws", IOLocal(0).flatMap(l => l.update(_ => throw Boom()).map(_ => 1)))
    run("handleError", IOLocal(0).flatMap(_.update(_ => throw Boom())).handleError(_ => "handled"))
    run("guarantee", IO.ref(false).flatMap(r => IOLocal(0).flatMap(_.update(_ => throw Boom())).guarantee(r.set(true)).attempt.flatMap(a => r.get.map(f => s"$a fin=$f"))))
    println("PROBE END")
  }
}
