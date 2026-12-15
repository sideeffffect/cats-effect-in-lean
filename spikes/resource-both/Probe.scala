//> using scala 3.3.7
//> using dep org.typelevel::cats-effect-testkit:3.7.1
import cats.effect.*
import cats.effect.testkit.TestControl
import cats.syntax.all.*
import scala.concurrent.duration.*

object Probe extends IOApp.Simple {
  case object Boom extends RuntimeException("boom")
  def rec(log: Ref[IO, List[String]], name: String) =
    Resource.makeCase(IO.unit)((_, ec) => log.update(s"$name:$ec" :: _))
  def scen(label: String, mk: Ref[IO, List[String]] => IO[Unit]) =
    TestControl.executeEmbed(IO.ref(List.empty[String]).flatMap(l => mk(l).attempt.flatMap(r => l.get.map(x => (r, x.reverse)))))
      .flatMap(r => IO.println(s"$label: $r"))
  def run = for {
    _ <- scen("useErr", l => rec(l, "L").both(rec(l, "R")).use(_ => IO.raiseError(Boom)))
    _ <- scen("rightAcqErr", l => rec(l, "L").both(rec(l, "R").evalMap(_ => IO.sleep(1.second) *> IO.raiseError[Unit](Boom))).use_)
    _ <- scen("rightAcqCanc", l => rec(l, "L").both(rec(l, "R").evalMap(_ => IO.sleep(1.second) *> IO.canceled)).use_.start.flatMap(_.join).void)
    _ <- scen("leftErrRightCanc", l => rec(l, "L").evalMap(_ => IO.sleep(2.second) *> IO.raiseError[Unit](Boom)).both(rec(l, "R").evalMap(_ => IO.sleep(1.second) *> IO.canceled)).use_.start.flatMap(_.join).void)
    _ <- scen("leftCancRightErr", l => rec(l, "L").evalMap(_ => IO.sleep(1.second) *> IO.canceled).both(rec(l, "R").evalMap(_ => IO.sleep(2.second) *> IO.raiseError[Unit](Boom))).use_.start.flatMap(oc => oc.join).flatMap(oc => IO.println(oc)))
    _ <- scen("outerCancel", l => rec(l, "L").both(rec(l, "R")).use(_ => IO.never).start.flatMap(f => IO.sleep(1.second) *> f.cancel))
  } yield ()
}
