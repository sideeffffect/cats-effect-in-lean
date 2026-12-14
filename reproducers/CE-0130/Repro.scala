//> using scala 3.3.7
//> using dep org.typelevel::cats-effect:3.7.1

// CE-0130: the `access` setter of a `MapRef` key fails after a write to ANOTHER key, for the
// factories built on one immutable map (`ofSingleImmutableMap`, `inSingleImmutableMap`,
// `fromSingleImmutableMapRef`) and for `ofShardedImmutableMap` when both keys are in one shard.
// The `ConcurrentHashMap` and `TrieMap` factories return `true`.
//
// Ref.scala:67-77 at v3.7.1 (`access`): "The setter attempts to modify the contents from the
// snapshot to the new value (and return `true`). If it cannot do this (because the contents changed
// since taking the snapshot), the setter is a noop and returns `false`." MapRef.scala:28-34: "This is
// a total map from K to Ref[F, V]."
//
// MapRef.scala:157-159: `fromSingleImmutableMapRef` = `k => Ref.lens(ref)(_.get(k), m =>
// _.fold(m - k)(v => m + (k -> v)))`. LensRef.access (Ref.scala:454-458) = `underlying.access` mapped:
// the setter is `b => update(lensSet(a)(b))` with the snapshot `a` of the WHOLE map, and the
// SyncRef setter (SyncRef.scala:47-52) is `compareAndSet(snapshot, newMap)`: any change of the map
// (another key) makes it fail. `ofShardedImmutableMap` uses one such lens per shard
// (MapRef.scala:72-131).
//
// Each case: an empty map; `access` key 0 (snapshot None); `setKeyValue(1)` on key 1; then the
// setter of key 0 with `Some(42)`. Key 0 did not change. The program prints the setter result and
// key 0 afterwards. Sequential, one fiber, no scheduling: deterministic.
// The last line is REPRODUCED CE-0130 if `ofSingleImmutableMap`, `inSingleImmutableMap` and
// `ofShardedImmutableMap(1)` return false while `ofConcurrentHashMap` returns true.

import cats.effect.{IO, IOApp, SyncIO}
import cats.effect.std.MapRef
import cats.syntax.all.*

object Repro extends IOApp.Simple {

  def scenario(name: String, mk: IO[MapRef[IO, Int, Option[Int]]]): IO[Boolean] =
    for {
      m <- mk
      acc <- m(0).access
      (snapshot, setter) = acc
      _ <- m(1).set(Some(1))
      ok <- setter(Some(42))
      k0 <- m(0).get
      k1 <- m(1).get
      _ <- IO.println(s"$name: snapshot=$snapshot setter=$ok key0=$k0 key1=$k1")
    } yield ok

  def run: IO[Unit] =
    for {
      chm <- scenario("ofConcurrentHashMap", MapRef.ofConcurrentHashMap[IO, Int, Int]())
      trie <- scenario("ofScalaConcurrentTrieMap", MapRef.ofScalaConcurrentTrieMap[IO, Int, Int])
      single <- scenario("ofSingleImmutableMap", MapRef.ofSingleImmutableMap[IO, Int, Int]())
      inSingle <- scenario(
        "inSingleImmutableMap",
        MapRef.inSingleImmutableMap[SyncIO, IO, Int, Int]().to[IO])
      sh1 <- scenario("ofShardedImmutableMap(1)", MapRef.ofShardedImmutableMap[IO, Int, Int](1))
      sh2 <- scenario("ofShardedImmutableMap(2)", MapRef.ofShardedImmutableMap[IO, Int, Int](2))
      // the same with withDefaultValue (MapRef.scala:550-551): the default wrapper keeps the setter
      dflt <- for {
        m <- MapRef.ofSingleImmutableMap[IO, Int, Int]()
        md = m.withDefaultValue(0)
        acc <- md(0).access
        _ <- m(1).set(Some(1))
        ok <- acc._2(42)
        k0 <- m(0).get
        _ <- IO.println(s"ofSingleImmutableMap.withDefaultValue(0): setter=$ok key0=$k0")
      } yield ok
      reproduced = chm && trie && !single && !inSingle && !sh1 && sh2 && !dflt
      _ <- IO.println(if (reproduced) "REPRODUCED CE-0130" else "NOT REPRODUCED CE-0130")
    } yield ()
}
