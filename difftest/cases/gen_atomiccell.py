"""Fixed cases for the format v2 ops of Phase 7 track A: `std.AtomicCell`.

Ops: `acOf`, `acEmpty`, `acGet`, `acSet`, `acGetAndSet`, `acModify`, `acUpdate`, `acGetAndUpdate`,
`acUpdateAndGet`, `acEvalModify`, `acEvalUpdate`, `acEvalGetAndUpdate`, `acEvalUpdateAndGet`
(wiki/methodology/difftest-program-format.md). The cases cover both implementations of
`AtomicCell.scala` at v3.7.1 (`AsyncImpl`: `acOf` k 0 and `acEmpty`; `ConcurrentImpl`: `acOf` k 1):
every operation alone; a user function that raises (pure and effectful); an effect that cancels
itself; contention (a second fiber waits for the lock while the first one's effect cedes); a
`get` while another fiber's effect runs; a waiter canceled by the parent and by an external
`cancel` choice; the holder canceled while its effect runs (the lock is released, the cell keeps
its value); an operation on the same cell inside an effect (the documented deadlock: the lock is
not reentrant); small `runtime` thresholds (auto-yield inside the lock).

Usage: python3 difftest/cases/gen_atomiccell.py   (writes atomiccell.jsonl; then
difftest/run.sh difftest/cases/atomiccell.jsonl > difftest/cases/atomiccell.expected.jsonl)
"""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
UNIT = {"t": "unit"}


def N(n): return {"t": "nat", "v": n}
def V(x): return {"t": "var", "x": x}
def op(o, **k): d = {"op": o}; d.update(k); return d
def seq(*ps): return op("seq", ps=list(ps))
def bind(x, e, k): return op("bind", x=x, e=e, k=k)
def tr(e): return op("map", e=e, fn=1)          # result into the trace (`call fn 1`)
def mark(k): return op("delay", fn=1, arg=N(k))
def start(e): return op("start", e=e)
def cede(n=1): return [op("cede") for _ in range(n)]


def of(k, v=5): return op("acOf", k=k, v=N(v))
def get(): return op("acGet", c=V("c"))
def setv(n): return op("acSet", c=V("c"), v=N(n))
def gas(n): return op("acGetAndSet", c=V("c"), v=N(n))
def pf(o, fn): return op(o, c=V("c"), fn=fn)
def ev(o, *body): return op(o, c=V("c"), x="a", e=seq(*body) if len(body) > 1 else body[0])
def inc(): return op("delay", fn=2, arg=V("a"))     # a + 1
def incOld(): return op("delay", fn=5, arg=V("a"))  # (a + 1, a)


def case(cid, prog, choices=None, runtime=None):
    c = {"v": 2, "id": cid, "mode": "replay"}
    if choices:
        c["choices"] = choices
    if runtime:
        c["runtime"] = runtime
    c["prog"] = prog
    return c


def all_ops():
    return [tr(get()), tr(setv(7)), tr(gas(3)), tr(pf("acModify", 5)), tr(pf("acUpdate", 2)),
            tr(pf("acGetAndUpdate", 2)), tr(pf("acUpdateAndGet", 2)), tr(ev("acEvalModify", mark(11), incOld())),
            tr(ev("acEvalUpdate", mark(12), inc())), tr(ev("acEvalGetAndUpdate", mark(13), inc())),
            tr(ev("acEvalUpdateAndGet", mark(14), inc())), get()]


cases = []
for k, mk in (("async", of(0)), ("conc", of(1)), ("empty", op("acEmpty"))):
    cases.append(case(f"ac-all-ops-{k}", bind("c", mk, seq(*all_ops()))))
    # raising user functions: the cell keeps its value, the lock is free afterwards
    cases.append(case(f"ac-raise-{k}", bind("c", mk, seq(
        op("attempt", e=pf("acModify", 3)), op("attempt", e=pf("acUpdate", 3)),
        op("attempt", e=ev("acEvalModify", mark(21), op("raise", code=4))),
        op("attempt", e=ev("acEvalUpdate", *cede(2), op("raise", code=5))),
        tr(pf("acUpdate", 2)), get()))))
    # contention: fiber 1 holds the lock and cedes; the parent waits for the lock
    cases.append(case(f"ac-contention-{k}", bind("c", mk, bind("f", start(
        tr(ev("acEvalUpdate", mark(31), *cede(3), inc()))), seq(
        op("cede"), tr(get()), tr(ev("acEvalUpdateAndGet", mark(32), inc())),
        op("join", f=V("f")), get())))))
    # self-cancel inside the effect: the fiber is canceled, the cell keeps its value
    cases.append(case(f"ac-selfcancel-{k}", bind("c", mk, bind("f", start(
        ev("acEvalModify", mark(41), op("canceled"), incOld())), seq(
        op("join", f=V("f")), tr(pf("acUpdate", 2)), get())))))
    # the holder is canceled by the parent while its effect cedes (onCancel finalizer)
    cases.append(case(f"ac-cancel-holder-{k}", bind("c", mk, bind("f", start(
        ev("acEvalUpdate", op("onCancel", e=seq(mark(51), *cede(4), inc()), fin=mark(52)))), seq(
        op("cede"), op("cancel", f=V("f")), op("join", f=V("f")), tr(pf("acGetAndUpdate", 2)), get())))))
    # a waiter is canceled by the parent; the holder finishes; then the parent updates
    cases.append(case(f"ac-cancel-waiter-{k}", bind("c", mk, bind("f", start(
        tr(ev("acEvalUpdate", mark(61), *cede(3), inc()))), bind("g", start(
        tr(pf("acUpdate", 2))), seq(
        op("cede"), op("cancel", f=V("g")), op("join", f=V("f")), op("join", f=V("g")),
        tr(pf("acUpdateAndGet", 2)), get()))))))
for k in (0, 1):
    # external cancel choice of the waiting fiber (handle 2)
    p = bind("c", of(k), bind("f", start(tr(ev("acEvalUpdate", mark(71), *cede(3), inc()))), bind("g", start(
        tr(pf("acUpdate", 2))), seq(*cede(4), op("join", f=V("f")), op("attempt", e=op("join", f=V("g"))), get()))))
    for st in (1, 2, 3, 4):
        cases.append(case(f"ac-extcancel-{k}-{st}", p, choices=[0] * st + [{"cancel": 2}]))
    # an operation on the same cell inside the effect: the lock is not reentrant (blocked)
    cases.append(case(f"ac-reentrant-{k}", bind("c", of(k), seq(
        tr(ev("acEvalUpdate", mark(81), op("acSet", c=V("c"), v=N(9)), inc())), get()))))
    # `get` does not take the lock: it sees the old value while the effect runs
    cases.append(case(f"ac-get-unlocked-{k}", bind("c", of(k), bind("f", start(
        tr(ev("acEvalModify", mark(91), op("never")))), seq(
        op("cede"), tr(get()), op("cancel", f=V("f")), tr(get()), tr(gas(2)), get())))))
    # small thresholds: auto-yield inside the lock, three fibers
    q = bind("c", of(k), bind("f", start(seq(tr(pf("acUpdate", 2)), tr(ev("acEvalUpdate", inc())))), bind(
        "g", start(seq(tr(pf("acModify", 5)), tr(ev("acEvalGetAndUpdate", inc())))), seq(
        tr(pf("acUpdateAndGet", 2)), op("join", f=V("f")), op("join", f=V("g")), get()))))
    for a in (2, 3, 5):
        cases.append(case(f"ac-preempt-{k}-{a}", q, runtime={"cancelationCheckThreshold": 1, "autoYieldThreshold": a}))

with open(HERE / "atomiccell.jsonl", "w") as f:
    for c in cases:
        f.write(json.dumps(c) + "\n")
print(len(cases), "cases")
