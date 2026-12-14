"""Fixed cases for the format v2 ops of Phase 7 track D: `std.Dequeue` and `std.PQueue`.

Ops: `dqNew`, `dqOfferBack`, `dqOfferFront`, `dqTryOfferBack`, `dqTryOfferFront`, `dqTakeBack`,
`dqTakeFront`, `dqTryTakeBack`, `dqTryTakeFront`, `dqReverse`, `dqSize`, `dqTryOfferBackN`,
`dqTryOfferFrontN`, `dqTryTakeBackN`, `dqTryTakeFrontN`, `pqNew`, `pqOffer`, `pqTryOffer`, `pqTake`,
`pqTryTake`, `pqSize`, `pqTryOfferN`, `pqTryTakeN` (wiki/methodology/difftest-program-format.md).
The cases cover `Dequeue.scala` and `PQueue.scala` at v3.7.1: every operation alone (bounded,
unbounded, `bounded(0)`); both ends; `reverse`; the batch methods with a full and a partial
acceptance; CE-0120 (`tryOfferFrontN` puts only the first element at the front); a blocked taker
woken by an offer at either end; a blocked offerer woken by a take at either end; a canceled
taker and a canceled offerer (the cleanup paths); `take` canceled after the offer completed its
`Deferred` (the element moves to the next taker); the priority order with duplicates.

Usage: python3 difftest/cases/gen_dequeue.py   (writes dequeue.jsonl; then
difftest/run.sh difftest/cases/dequeue.jsonl > difftest/cases/dequeue.expected.jsonl)
"""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
UNIT = {"t": "unit"}


def N(n): return {"t": "nat", "v": n}
def V(x): return {"t": "var", "x": x}
def L(*xs):
    v = UNIT
    for x in reversed(xs):
        v = {"t": "pair", "a": N(x), "b": v}
    return v
def op(o, **k): d = {"op": o}; d.update(k); return d
def seq(*ps): return op("seq", ps=list(ps))
def bind(x, e, k): return op("bind", x=x, e=e, k=k)
def tr(e): return op("map", e=e, fn=1)          # result into the trace (`call fn 1`)
def start(e): return op("start", e=e)
def cede(n=1): return [op("cede") for _ in range(n)]


Q = V("q")


def dq(cap=3, unb=0): return op("dqNew", cap=cap, unb=unb)
def pq(cap=3, unb=0): return op("pqNew", cap=cap, unb=unb)
def d(o, **k): return op(o, q=Q, **k)


def case(cid, prog, choices=None):
    c = {"v": 2, "id": cid, "mode": "replay"}
    if choices:
        c["choices"] = choices
    c["prog"] = prog
    return c


def dq_all_ops():
    return [tr(d("dqOfferBack", v=N(1))), tr(d("dqOfferFront", v=N(2))), tr(d("dqTryOfferBack", v=N(3))),
            tr(d("dqTryOfferFront", v=N(4))), tr(d("dqSize")), tr(d("dqTakeBack")), tr(d("dqTakeFront")),
            tr(d("dqReverse")), tr(d("dqTryTakeBack")), tr(d("dqTryTakeFront")), tr(d("dqTryTakeFront")),
            tr(d("dqTryOfferBackN", v=L(5, 6, 7, 8))), tr(d("dqTryOfferFrontN", v=L(9))),
            tr(d("dqTryTakeBackN", n=2)), tr(d("dqTryTakeFrontN", n=0)), tr(d("dqSize"))]


def pq_all_ops():
    return [tr(d("pqOffer", v=N(5))), tr(d("pqOffer", v=N(2))), tr(d("pqTryOffer", v=N(7))),
            tr(d("pqTryOffer", v=N(1))), tr(d("pqSize")), tr(d("pqTake")), tr(d("pqTryTake")),
            tr(d("pqTryOfferN", v=L(4, 2, 9))), tr(d("pqTryTakeN", n=2)), tr(d("pqTryTakeN", n=0)),
            tr(d("pqTryTake")), tr(d("pqSize"))]


def cases():
    out = []
    for cap, unb, tag in [(3, 0, "b3"), (0, 0, "b0"), (1, 0, "b1"), (5, 1, "unb")]:
        out.append(case(f"dq-all-ops-{tag}", bind("q", dq(cap, unb), seq(*dq_all_ops()))))
        out.append(case(f"pq-all-ops-{tag}", bind("q", pq(cap, unb), seq(*pq_all_ops()))))
    # CE-0120: `tryOfferFrontN(List(2, 3))` after `offerBack(1)`: the drain is 2, 1, 3
    out.append(case("dq-ce0120-front-n", bind("q", dq(0, 1), seq(
        d("dqOfferBack", v=N(1)), tr(d("dqTryOfferFrontN", v=L(2, 3))), tr(d("dqTryTakeFrontN", n=0))))))
    out.append(case("dq-ce0120-front-n-partial", bind("q", dq(3), seq(
        d("dqOfferBack", v=N(1)), tr(d("dqTryOfferFrontN", v=L(2, 3, 4))), tr(d("dqTryTakeFrontN", n=0))))))
    out.append(case("dq-back-n-partial", bind("q", dq(2), seq(
        tr(d("dqTryOfferBackN", v=L(2, 3, 4))), tr(d("dqTryTakeBackN", n=5))))))
    # a blocked taker woken by an offer (front, back)
    for end in ["dqOfferBack", "dqOfferFront"]:
        for tk in ["dqTakeFront", "dqTakeBack"]:
            out.append(case(f"dq-taker-{tk}-{end}", bind("q", dq(2), bind("f", start(tr(d(tk))), seq(
                *cede(2), tr(d(end, v=N(7))), tr(op("join", f=V("f"))), tr(d("dqSize")))))))
    # a blocked offerer woken by a take (front, back)
    for tk in ["dqTakeFront", "dqTakeBack", "dqTryTakeFront", "dqTryTakeBack"]:
        out.append(case(f"dq-offerer-{tk}", bind("q", dq(1), seq(
            d("dqOfferBack", v=N(1)), bind("f", start(tr(d("dqOfferFront", v=N(2)))), seq(
                *cede(2), tr(d(tk)), tr(op("join", f=V("f"))), tr(d("dqTryTakeFrontN", n=0))))))))
    # cancel a blocked taker, then offer: the element stays
    out.append(case("dq-cancel-taker", bind("q", dq(2), bind("f", start(tr(d("dqTakeFront"))), seq(
        *cede(2), op("cancel", f=V("f")), tr(d("dqOfferBack", v=N(3))), tr(d("dqSize")),
        tr(d("dqTryTakeBack")))))))
    # cancel a blocked offerer: the element is not added; the next offerer is notified
    out.append(case("dq-cancel-offerer", bind("q", dq(1), seq(
        d("dqOfferBack", v=N(1)), bind("f", start(tr(d("dqOfferBack", v=N(2)))), bind("g", start(tr(d("dqOfferFront", v=N(3)))), seq(
            *cede(2), op("cancel", f=V("f")), tr(d("dqTakeFront")), tr(op("join", f=V("g"))),
            tr(d("dqTryTakeFrontN", n=0)))))))))
    # cancel a taker after the offer completed its Deferred (external cancel choice)
    for k in range(1, 6):
        out.append(case(f"dq-cancel-race-{k}", bind("q", dq(2), bind("f", start(tr(d("dqTakeFront"))), bind("g", start(tr(d("dqTakeBack"))), seq(
            *cede(2), start(op("cancel", f=V("f"))), *cede(k % 3), tr(d("dqOfferBack", v=N(4))),
            *cede(3), tr(d("dqSize")), tr(d("dqTryTakeFront")), op("cancel", f=V("g"))))))))
    # priority queue: blocked taker, canceled taker, duplicates
    out.append(case("pq-taker", bind("q", pq(2), bind("f", start(tr(d("pqTake"))), seq(
        *cede(2), tr(d("pqOffer", v=N(7))), tr(op("join", f=V("f"))), tr(d("pqSize")))))))
    out.append(case("pq-offerer", bind("q", pq(1), seq(
        d("pqOffer", v=N(4)), bind("f", start(tr(d("pqOffer", v=N(2)))), seq(
            *cede(2), tr(d("pqTake")), tr(op("join", f=V("f"))), tr(d("pqTryTakeN", n=0))))))))
    out.append(case("pq-cancel-taker", bind("q", pq(2), bind("f", start(tr(d("pqTake"))), bind("g", start(tr(d("pqTake"))), seq(
        *cede(2), op("cancel", f=V("f")), tr(d("pqOffer", v=N(3))), tr(op("join", f=V("g"))), tr(d("pqSize"))))))))
    out.append(case("pq-dups", bind("q", pq(0, 1), seq(
        tr(d("pqTryOfferN", v=L(3, 1, 3, 2, 1, 5, 0, 3))), tr(d("pqTryTakeN", n=0))))))
    return out


if __name__ == "__main__":
    with open(HERE / "dequeue.jsonl", "w") as f:
        for c in cases():
            f.write(json.dumps(c) + "\n")
