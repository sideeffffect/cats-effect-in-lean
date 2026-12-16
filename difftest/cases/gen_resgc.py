"""Fixed cases: `rGuaranteeCase` (Phase 8, batch 8.11, track N6, CE-0146).

`I_R(res).guaranteeCase(fin)` where `fin` throws, raises, or completes (`Resource.scala:593-608`).
When `fin(Succeeded)` throws, the release of `res` does not run (CE-0146: `fin(...).use_` is the
receiver of `.handleErrorWith`, so the throw happens before the handler exists). When `fin`
raises or completes, the release runs. Shapes: `make` with each `fin` kind for the succeeded and
the other branch; after and before another `make`; each under `use`, `allocated`,
`allocatedCase`, `attempt`, a `use` body that raises or cancels, and one side of `both`; the
same programs under TestControl. The expected file shows what the real library does.

Usage: python3 difftest/cases/gen_resgc.py   (writes resgc.jsonl)
"""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
UNIT = {"t": "unit"}


def N(n): return {"t": "nat", "v": n}
def op(o, **k): d = {"op": o}; d.update(k); return d
def seq(*ps): return op("seq", ps=list(ps))
def delay(fn, arg=UNIT): return op("delay", fn=fn, arg=arg)
def emit(n): return delay(1, N(n))  # `call` event with arg n (user fn 1 = unit)
def pure(v): return op("pure", v=v)
def make(acq, x, rel): return op("rMake", acq=acq, x=x, rel=rel)
def rfm(r, x, k): return op("rFlatMap", res=r, x=x, k=k)
def rpure(v): return op("rPure", v=v)
def reval(e): return op("rEval", e=e)
def rthrow(c): return op("rThrow", code=c)
def gc(r, s, o): return op("rGuaranteeCase", res=r, succ=s, other=o)
def use(r, x, k): return op("rUse", res=r, x=x, k=k)
def allocated(r, x, k): return op("rAllocated", res=r, x=x, k=k)
def both(a, b): return op("rBoth", a=a, b=b)
def attempt(e): return op("attempt", e=e)


def mk(n):
    """`make(emit n; pure n)(_ => emit (100 + n))`."""
    return make(seq(emit(n), pure(N(n))), "a", emit(100 + n))


def cases():
    out = []

    def add(name, prog):
        out.append({"v": 2, "id": f"resgc-{name}", "mode": "replay", "prog": prog})
        out.append({"v": 2, "id": f"resgc-{name}~tc", "mode": "testcontrol", "seed": 1, "prog": prog})

    fins = {
        "throw": rthrow(5),
        "raise": reval(seq(emit(60), op("raise", code=6))),
        "emit": reval(emit(61)),
        "pure": rpure(UNIT),
        "make": mk(7),
    }
    shapes = {}
    for fn, f in fins.items():
        shapes[f"s{fn}"] = gc(mk(1), f, reval(emit(62)))
        shapes[f"o{fn}"] = gc(mk(1), reval(emit(63)), f)
    shapes["after"] = rfm(mk(2), "y", gc(mk(1), rthrow(5), rpure(UNIT)))
    shapes["before"] = rfm(gc(mk(1), rthrow(5), rpure(UNIT)), "y", mk(2))
    shapes["before-raise"] = rfm(gc(mk(1), reval(emit(63)), rthrow(5)), "y", reval(op("raise", code=8)))
    shapes["nested"] = gc(gc(mk(1), rthrow(5), rpure(UNIT)), reval(emit(64)), reval(emit(65)))
    for sn, r in shapes.items():
        add(f"{sn}-use", use(r, "v", emit(50)))
        add(f"{sn}-use-raise", attempt(use(r, "v", seq(emit(50), op("raise", code=9)))))
        add(f"{sn}-use-cancel", use(r, "v", seq(emit(50), op("canceled"))))
        add(f"{sn}-alloc", attempt(allocated(r, "v", emit(50))))
        add(f"{sn}-allocatedCase", op("allocatedCase", res=r))
    add("both-left", attempt(use(both(shapes["sthrow"], mk(3)), "v", emit(50))))
    add("both-right", attempt(use(both(mk(3), shapes["sthrow"]), "v", emit(50))))
    add("both-other", use(both(mk(3), shapes["othrow"]), "v", op("canceled")))
    return out


def main():
    cs = cases()
    with open(HERE / "resgc.jsonl", "w") as f:
        for c in cs:
            f.write(json.dumps(c, separators=(",", ":")) + "\n")
    print(f"{len(cs)} cases")


if __name__ == "__main__":
    main()
