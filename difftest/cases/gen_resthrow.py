"""Fixed cases: `rThrow` (Phase 8, batch 8.10, track N5, CE-0145).

A `flatMap` function after a `make` throws (`rFlatMap(res, x, rThrow(c))`). Under
`allocatedCase` and `allocated` the release of the `make` does not run (CE-0145: `Resource.scala:507`
evaluates `continue(head(b), ...)` before `.onCancel`/`.onError` exist). Under `use` (`fold`,
`F.bracketFull`) and `both` the release runs. Shapes: directly after `make`, after a `map`
(`Pure` frame), after two `make`s, after a leading `Resource.pure`; each under `allocatedCase`,
`allocated`, `use`, and `attempt`; `both` with a throwing side; the same programs under
TestControl. The expected file shows what the real library does.

Usage: python3 difftest/cases/gen_resthrow.py   (writes resthrow.jsonl)
"""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
UNIT = {"t": "unit"}


def N(n): return {"t": "nat", "v": n}
def V(x): return {"t": "var", "x": x}
def op(o, **k): d = {"op": o}; d.update(k); return d
def seq(*ps): return op("seq", ps=list(ps))
def delay(fn, arg=UNIT): return op("delay", fn=fn, arg=arg)
def emit(n): return delay(1, N(n))  # `call` event with arg n (user fn 1 = unit)
def pure(v): return op("pure", v=v)
def make(acq, x, rel): return op("rMake", acq=acq, x=x, rel=rel)
def rfm(r, x, k): return op("rFlatMap", res=r, x=x, k=k)
def rpure(v): return op("rPure", v=v)
def rthrow(c): return op("rThrow", code=c)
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
        out.append({"v": 2, "id": f"resthrow-{name}", "mode": "replay", "prog": prog})
        out.append({"v": 2, "id": f"resthrow-{name}~tc", "mode": "testcontrol", "seed": 1, "prog": prog})

    shapes = {
        "make": rfm(mk(1), "x", rthrow(5)),
        "map": rfm(rfm(mk(1), "y", rpure(V("y"))), "x", rthrow(5)),
        "two": rfm(mk(1), "y", rfm(mk(2), "x", rthrow(5))),
        "after": rfm(rfm(mk(1), "y", mk(2)), "x", rthrow(5)),
        "pure": rfm(rpure(N(3)), "x", rfm(mk(1), "y", rthrow(5))),
    }
    for sn, r in shapes.items():
        add(f"{sn}-allocatedCase", op("allocatedCase", res=r))
        add(f"{sn}-alloc", allocated(r, "v", emit(50)))
        add(f"{sn}-use", use(r, "v", emit(50)))
        add(f"{sn}-attempt-alloc", attempt(allocated(r, "v", emit(50))))
        add(f"{sn}-attempt-use", attempt(use(r, "v", emit(50))))
    add("both-left", use(both(shapes["make"], mk(3)), "v", emit(50)))
    add("both-right", use(both(mk(3), shapes["make"]), "v", emit(50)))
    add("both-alloc", allocated(both(mk(3), shapes["make"]), "v", emit(50)))
    return out


def main():
    cs = cases()
    with open(HERE / "resthrow.jsonl", "w") as f:
        for c in cs:
            f.write(json.dumps(c, separators=(",", ":")) + "\n")
    print(f"{len(cs)} cases")


if __name__ == "__main__":
    main()
