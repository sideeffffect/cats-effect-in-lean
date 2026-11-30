"""Fixed cases for the format v2 ops of track H (Phase 7): `hsUse`, `hsSwap`, `hsGet`, `hsClear`
(`std.NonEmptyHotswap` and the deprecated `std.Hotswap` at v3.7.1).

Hand cases: swap and get in the body (traces of acquire/release order); `Hotswap.create` with a
clear and a get after the close (`IllegalStateException`); CE-0100 (late `get` in a fiber, then a
late `swap`: blocked); one-fiber programs with small auto-yield thresholds (the iteration counts of
the `get`/`swap` paths and of `raise`). Then 40 generated cases with a `tpl_hs` scenario
(`gen.gen_case`, seed 9100, `tpl_hs` boost 12.5; the first 40 that contain `hsUse`).

Usage: python3 difftest/cases/gen_hotswap.py   (writes track_h_hotswap.jsonl; then
difftest/run.sh difftest/cases/track_h_hotswap.jsonl > difftest/cases/track_h_hotswap.expected.jsonl)
"""
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'py'))
import gen  # noqa: E402

UNIT = {"t": "unit"}


def N(n): return {"t": "nat", "v": n}
def V(x): return {"t": "var", "x": x}
def op(o, **k): d = {"op": o}; d.update(k); return d
def seq(*ps): return op("seq", ps=list(ps))
def emit(n): return op("delay", fn=1, arg=N(n))
def pure(v): return op("pure", v=v)
def res(a, r): return op("rMake", acq=seq(emit(a), pure(N(a))), x="a", rel=emit(r))


R1 = op("rPure", v=N(1))
H = V("h")
GET = op("hsGet", h=H, y="y", e=op("delay", fn=1, arg=V("y")))
cases = []


def case(i, prog, runtime=None):
    c = {"v": 2, "id": f"hs{i}", "mode": "replay", "prog": prog}
    if runtime:
        c["runtime"] = {"cancelationCheckThreshold": 1, "autoYieldThreshold": runtime}
    cases.append(c)


case(1, op("hsUse", kind=0, res=res(10, 11), x="h", k=seq(op("hsSwap", h=H, res=res(20, 21)), GET)))
case(2, op("bind", x="h", e=op("hsUse", kind=2, x="h", k=seq(op("hsSwap", h=H, res=res(20, 21)),
     op("hsClear", h=H), GET, pure(H))), k=op("attempt", e=GET)))
case(3, op("bind", x="h", e=op("hsUse", kind=0, res=R1, x="h", k=pure(H)),
     k=seq(op("start", e=op("hsGet", h=H, y="y", e=pure(UNIT))), op("cede"),
           op("hsSwap", h=H, res=res(30, 31)), pure(UNIT))))
case(4, op("hsUse", kind=1, x="h", k=seq(op("hsSwap", h=H, res=res(40, 41)), GET, op("hsClear", h=H), GET)))
case(5, op("hsUse", kind=3, res=res(50, 51), x="p", k=op("split", on=V("p"), a="h", b="r",
     k=seq(op("delay", fn=1, arg=V("r")), op("bind", x="z", e=op("hsSwap", h=H, res=res(60, 61)),
           k=op("delay", fn=1, arg=V("z"))), GET))))
for ay in (2, 3, 5):
    case(10 + ay, op("bind", x="h", e=op("hsUse", kind=0, res=R1, x="h", k=pure(H)), k=GET), ay)
    case(20 + ay, op("hsUse", kind=0, res=R1, x="h", k=seq(op("hsSwap", h=H, res=R1), GET)), ay)
w = {**gen.WEIGHTS, 'tpl_hs': 12.5}
i = 0
while len(cases) < 51:
    c = gen.gen_case(9100, i, weights=w)
    i += 1
    if '"hsUse"' in json.dumps(c):
        cases.append(c)
(HERE / 'track_h_hotswap.jsonl').write_text(''.join(json.dumps(c) + '\n' for c in cases))
