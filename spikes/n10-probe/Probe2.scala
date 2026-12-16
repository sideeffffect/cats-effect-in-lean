//> using scala 3.3.7
//> using dep org.typelevel::cats-effect:3.7.1

// Track N10, round 10, R4: `uncancelable` body throw, IO vs SyncIO (MonadCancel.Uncancelable mixin).
import cats.effect.*
import cats.effect.kernel.*
import cats.syntax.all.*
import cats.effect.unsafe.implicits.global
import scala.util.Try

object Probe2 {
  final class X extends RuntimeException("X")
  def main(args: Array[String]): Unit = {
    println("A IO.uncancelable(throw).attempt: " + Try(IO.uncancelable[Int](_ => throw new X).attempt.unsafeRunSync()))
    println("B SyncIO uncancelable(throw).attempt: " + Try(Sync[SyncIO].uncancelable[Int](_ => throw new X).attempt.unsafeRunSync()))
    var n = 0
    val p = Sync[SyncIO].uncancelable(_ => { n += 1; SyncIO.unit })
    println("C SyncIO body calls after build, before run: " + n)
    p.unsafeRunSync(); p.unsafeRunSync()
    println("C2 after two runs: " + n)
    var m = 0
    val q = IO.uncancelable(_ => { m += 1; IO.unit })
    println("D IO body calls after build: " + m)
    q.unsafeRunSync(); q.unsafeRunSync()
    println("D2 after two runs: " + m)
    println("E SyncIO.defer(uncancelable(throw)).attempt: " + Try(SyncIO.defer(Sync[SyncIO].uncancelable[Int](_ => throw new X)).attempt.unsafeRunSync()))
    println("DONE")
  }
}
