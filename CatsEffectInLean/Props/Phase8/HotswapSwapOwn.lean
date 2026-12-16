import CatsEffectInLean.Props.Phase7.Hotswap

/-!
# `Hotswap#swap` returns the `R` that it allocated (Phase 8, track N9)

`HS` = `std/shared/src/main/scala/cats/effect/std/Hotswap.scala`, `NH` =
`std/shared/src/main/scala/cats/effect/std/NonEmptyHotswap.scala`, both at `v3.7.1`.

The Scaladoc of the deprecated (but public) `Hotswap#swap` (`HS:57-58`, declaration `HS:73`): "Allocates a new resource,
closes the previous one if it exists, and returns the newly allocated `R`." Up to v3.6.x, `swap`
returned the `r` of its own `next.allocated` (`swapFinalizer(Acquired(r, fin)).as(r)`, `HS:136` at
`v3.6.4`). Since v3.7.0 `Hotswap.create` is a wrapper over `NonEmptyHotswap.empty` (`HS:105-119`, `swap` at `HS:109-113`):

```scala
override def swap(next: Resource[F, R]): F[R] = {
  // Warning: this leaks the contents of the Resource.
  // This is done intentionally to satisfy the mistakes of the old API
  nes.swap(next.map(_.some)) *> get.use(_.get.pure[F])
}
```

`nes.swap` (`NH:121-129`) installs `next` and gives the exclusive lock back. Then `get.use` takes
the shared lock again and reads the current resource. Between the two steps, another fiber can swap
in its own resource (then `swap` returns the other fiber's `R`) or `clear` (then `_.get` of `None`
throws `NoSuchElementException`).

## Statement

The harness of track H (`Props/Phase7/Hotswap.lean`, `run`): the hotswap kinds 2
(`Hotswap.create`) and 3 (`Hotswap.apply(res 0)`), fiber scripts of `swap j`, `get`, `getOpt`,
`clear`, each op as `op.attempt` with its result logged under the fiber's tag; the acquire of
resource `j` adds instance `i` = `pair (nat j) (nat releases)` to the instance table.

`hsSwapOwnV v`: all user programs pure, no cancels, no late ops; for every fuel and every `PChoice`
schedule: if the run stops, it stops `Succeeded(())`, and the `n`-th logged result of fiber `t`,
for a `swap j` op, is `Right(i)` where instance `i` is an instance of resource `j`.

Hypotheses (each a test-program shape, none assumes away the race):

* pure user programs: an acquire that raises gives a documented `Left` result, not an `R`; a lease
  body or a release that raises changes other ops. The race needs none of them.
* no cancels: a canceled fiber logs no result for its last op, and the conclusion asks for one
  result per op. `nes.swap` is `uncancelable` except the polled `next.allocated` and the lock wait.
* no late ops: a late op runs after the `use` scope (CE-0100, statement 4); not this race.

Resource indices: if two `swap` ops name the same `j`, the conclusion cannot tell their instances
apart (it is still true for a correct `swap`). The refuting inputs use distinct indices.

Wrong-function test: a `swap` that raises, hangs, or drops (`swapIO` variants 5, 6, 7) breaks the
statement: no `Succeeded(())` stop, or a `Left` result (variant 7 gives `NoSuchElementException`).
-/

namespace CatsEffectInLean.Props.Phase8.HotswapSwapOwn

open CatsEffectInLean.Model
open CatsEffectInLean.Props.Phase7.Hotswap

/-- Statement (track N9, CE-0149): with variant `v` (`v = 0` is Cats Effect v3.7.1). -/
def hsSwapOwnV (v : Nat) : Prop :=
  ∀ (u : UserEnv) (kind : Nat) (as rels' bs : List IO) (fs : List (List Op)),
    AllWF as rels' bs u → (kind = 2 ∨ kind = 3) → (∀ p ∈ as ++ rels' ++ bs, IsPure p) →
    ∀ (fuel : Nat) (sch : List PChoice) (h : Summary),
      (run kind as rels' bs fs [] [] u fuel sch v).halt = some h →
      h = .done (.succeeded .unit) ∧
      ∀ t < fs.length, ∀ (n j : Nat), (runOpsOf kind (fs.getD t []))[n]? = some (.swap j) →
        ∃ i m, (resultsOf t (logS (run kind as rels' bs fs [] [] u fuel sch v)))[n]? =
            some (.right (.nat i)) ∧
          (instances (refsOf (run kind as rels' bs fs [] [] u fuel sch v)))[i]? =
            some (.pair (.nat j) m)

/-- Registered: `Hotswap#swap` returns the `R` that it allocated (v3.7.1). -/
def hsSwapOwn : Prop := hsSwapOwnV 0

end CatsEffectInLean.Props.Phase8.HotswapSwapOwn
