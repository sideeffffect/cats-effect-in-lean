"""Fixed cases: IOLocal (Phase 8, batch 8.9, track N4).

`get`, `set`, `reset`, `update`, `modify`, `getAndSet`, `getAndReset`; two locals are
independent; a started fiber gets a copy of the parent's state at `start` (its changes are not
seen by the parent); an exception of the `update`/`modify` function leaves the run loop
(CE-0144: outcome `uncaught`), in the root and in a child; the same programs under TestControl.

Usage: python3 difftest/cases/gen_iolocal.py > difftest/cases/iolocal.jsonl
"""
import json


def N(n): return {"t": "nat", "v": n}
def V(x): return {"t": "var", "x": x}
def op(o, **k): d = {"op": o}; d.update(k); return d
def seq(*ps): return op("seq", ps=list(ps))
def bind(x, e, k): return op("bind", x=x, e=e, k=k)
def tr(e): return op("map", e=e, fn=1)  # the result to the trace
def new(x, v, k): return bind(x, op("localNew", v=N(v)), k)
def get(l): return op("localGet", l=V(l))
def set_(l, v): return op("localSet", l=V(l), v=N(v))
def upd(l, fn): return op("localUpdate", l=V(l), fn=fn)
def mod(l, fn): return op("localModify", l=V(l), fn=fn)


cases = []


def case(id, prog, mode="replay", **k):
    c = {"v": 2, "id": id, "mode": mode}
    c.update(k)
    c["prog"] = prog
    cases.append(c)
    if mode == "replay" and "choices" not in k:
        t = {"v": 2, "id": id + "~tc", "mode": "testcontrol", "seed": 1, "prog": prog}
        cases.append(t)


case("iolocal-get-default", new("l", 3, tr(get("l"))))
case("iolocal-set-get", new("l", 3, seq(set_("l", 5), tr(get("l")))))
case("iolocal-reset", new("l", 3, seq(set_("l", 5), op("localReset", l=V("l")), tr(get("l")))))
case("iolocal-update", new("l", 3, seq(upd("l", 2), upd("l", 2), tr(get("l")))))
case("iolocal-modify", new("l", 3, seq(tr(mod("l", 5)), tr(get("l")))))
case("iolocal-modify-dup", new("l", 3, seq(tr(mod("l", 4)), tr(get("l")))))
case("iolocal-getAndSet", new("l", 3, seq(tr(op("localGetAndSet", l=V("l"), v=N(9))), tr(get("l")))))
case("iolocal-getAndReset", new("l", 3, seq(set_("l", 6), tr(op("localGetAndReset", l=V("l"))), tr(get("l")))))
case("iolocal-two-locals",
     new("a", 1, new("b", 2, seq(set_("a", 7), upd("b", 2), tr(get("a")), tr(get("b"))))))
# the child sees the parent's value at start; the parent does not see the child's set
case("iolocal-child-copy",
     new("l", 0, seq(set_("l", 4),
                     bind("f", op("start", e=seq(tr(get("l")), set_("l", 8), tr(get("l")))),
                          seq(set_("l", 5), op("join", f=V("f")), tr(get("l")))))))
# the same with the child first (choice 1)
case("iolocal-child-copy-chosen",
     new("l", 0, seq(set_("l", 4),
                     bind("f", op("start", e=seq(tr(get("l")), set_("l", 8), tr(get("l")))),
                          seq(op("cede"), set_("l", 5), op("join", f=V("f")), tr(get("l")))))),
     choices=[0, 1, 0, 0])
# CE-0144: the function throws (fn 3 raises UserError(n)): the exception leaves the run loop
case("iolocal-update-throws", new("l", 4, op("attempt", e=tr(upd("l", 3)))))
case("iolocal-modify-throws", new("l", 2, op("attempt", e=tr(mod("l", 3)))))
case("iolocal-update-throws-guarantee",
     new("l", 4, op("guarantee", e=upd("l", 3), fin=op("delay", fn=1, arg=N(99)))))
# in a child: the run stops at the escape (the model stops the whole run)
case("iolocal-child-throws",
     new("l", 1, bind("f", op("start", e=upd("l", 3)),
                      seq(op("cede"), tr(get("l")), op("attempt", e=op("join", f=V("f")))))))

for c in cases:
    print(json.dumps(c, separators=(",", ":")))
