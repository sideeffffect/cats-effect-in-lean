package cats.effect.std

import cats.effect.{IO, Resource}
import cats.effect.difftest.Val

import scala.annotation.nowarn

/** Difftest access (format v2, Phase 7 track H) to the deprecated `Hotswap` (since 3.7.0) without
  * deprecation warnings at the call sites. The values are `AnyRef` in the harness table.
  */
@nowarn("cat=deprecation")
object HotswapShim:
  def create: Resource[IO, AnyRef] = Hotswap.create[IO, Val].map(h => h: AnyRef)
  def apply(r: Resource[IO, Val]): Resource[IO, (AnyRef, Val)] =
    Hotswap[IO, Val](r).map { case (h, v) => (h: AnyRef, v) }
  def swap(h: AnyRef, r: Resource[IO, Val]): IO[Val] = h.asInstanceOf[Hotswap[IO, Val]].swap(r)
  def get(h: AnyRef): Resource[IO, Option[Val]] = h.asInstanceOf[Hotswap[IO, Val]].get
  def clear(h: AnyRef): IO[Unit] = h.asInstanceOf[Hotswap[IO, Val]].clear

