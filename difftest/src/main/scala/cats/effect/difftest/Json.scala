package cats.effect.difftest

import ujson.Value

/** JSON codec for format v1 (v0 is the subset without the v1 ops). The decoder is strict:
  * unknown keys, unknown ops, handle literals in the input, unbound variables, poll misuse, a v1
  * op in a v0 case, a resource op outside a resource position, and `syncStep` below the root are
  * all decode errors.
  */
object Json:
  val FormatVersion = 2
  val Versions = Set(0L, 1L, 2L)
  /** `Int.MaxValue`: the largest `syncStep` limit. */
  val MaxLimit = 2147483647L
  val DefaultMaxSteps = 10000

  private def fail(msg: String): Nothing = throw DecodeError(msg)

  private def obj(j: Value, ctx: String): collection.Map[String, Value] = j match
    case o: ujson.Obj => o.value
    case _ => fail(s"$ctx: expected an object, got $j")

  private def keys(o: collection.Map[String, Value], allowed: Set[String], ctx: String): Unit =
    val extra = o.keySet.diff(allowed)
    if extra.nonEmpty then fail(s"$ctx: unknown keys ${extra.mkString(",")}")

  private def field(o: collection.Map[String, Value], k: String, ctx: String): Value =
    o.getOrElse(k, fail(s"$ctx: missing key '$k'"))

  private def nat(j: Value, ctx: String): Long = j match
    case ujson.Num(d) if d >= 0 && d == d.floor && d <= 9.0e15 => d.toLong
    case _ => fail(s"$ctx: expected a natural number, got $j")

  private def str(j: Value, ctx: String): String = j match
    case ujson.Str(s) if s.nonEmpty => s
    case _ => fail(s"$ctx: expected a non-empty string, got $j")

  // ------------------------------------------------------------------ values

  def decodeVal(j: Value): Val =
    val o = obj(j, "value")
    val t = str(field(o, "t", "value"), "value.t")
    def only(ks: String*) = keys(o, Set("t") ++ ks, s"value '$t'")
    t match
      case "unit" => only(); Val.VUnit
      case "bool" =>
        only("v")
        field(o, "v", t) match
          case ujson.Bool(b) => Val.VBool(b)
          case x => fail(s"bool: expected true/false, got $x")
      case "nat" => only("v"); Val.VNat(nat(field(o, "v", t), "nat.v"))
      case "pair" => only("a", "b"); Val.VPair(decodeVal(field(o, "a", t)), decodeVal(field(o, "b", t)))
      case "left" => only("v"); Val.VLeft(decodeVal(field(o, "v", t)))
      case "right" => only("v"); Val.VRight(decodeVal(field(o, "v", t)))
      case "succeeded" => only("v"); Val.VSucceeded(decodeVal(field(o, "v", t)))
      case "errored" => only("code"); Val.VErrored(Err.User(nat(field(o, "code", t), "errored.code")))
      case "canceled" => only(); Val.VCanceled
      case "fiber" | "ref" | "deferred" | "queue" | "memo" | "sem" | "mutex" | "latch" | "barrier" | "sup" | "disp" | "fut" | "hs" | "cell" | "dq" | "pq" | "mapref" | "setter" | "local" => fail(s"value '$t': handles cannot be literals")
      case _ => fail(s"unknown value tag '$t'")

  def encodeErr(e: Err): ujson.Obj = e match
    case Err.User(c) => ujson.Obj("t" -> "errored", "code" -> c.toDouble)
    case Err.Foreign(d) => ujson.Obj("t" -> "errored", "exn" -> d)

  def encodeVal(v: Val): Value = v match
    case Val.VUnit => ujson.Obj("t" -> "unit")
    case Val.VBool(b) => ujson.Obj("t" -> "bool", "v" -> b)
    case Val.VNat(n) => ujson.Obj("t" -> "nat", "v" -> n.toDouble)
    case Val.VPair(a, b) => ujson.Obj("t" -> "pair", "a" -> encodeVal(a), "b" -> encodeVal(b))
    case Val.VLeft(x) => ujson.Obj("t" -> "left", "v" -> encodeVal(x))
    case Val.VRight(x) => ujson.Obj("t" -> "right", "v" -> encodeVal(x))
    case Val.VSucceeded(x) => ujson.Obj("t" -> "succeeded", "v" -> encodeVal(x))
    case Val.VErrored(e) => encodeErr(e)
    case Val.VCanceled => ujson.Obj("t" -> "canceled")
    case Val.VFiber(i) => ujson.Obj("t" -> "fiber", "id" -> i)
    case Val.VRef(i) => ujson.Obj("t" -> "ref", "id" -> i)
    case Val.VDeferred(i) => ujson.Obj("t" -> "deferred", "id" -> i)
    case Val.VQueue(i) => ujson.Obj("t" -> "queue", "id" -> i)
    case Val.VMemo(i) => ujson.Obj("t" -> "memo", "id" -> i)
    case Val.VSem(i) => ujson.Obj("t" -> "sem", "id" -> i)
    case Val.VMutex(i) => ujson.Obj("t" -> "mutex", "id" -> i)
    case Val.VLatch(i) => ujson.Obj("t" -> "latch", "id" -> i)
    case Val.VBarrier(i) => ujson.Obj("t" -> "barrier", "id" -> i)
    case Val.VSup(i) => ujson.Obj("t" -> "sup", "id" -> i)
    case Val.VDisp(i) => ujson.Obj("t" -> "disp", "id" -> i)
    case Val.VFut(i) => ujson.Obj("t" -> "fut", "id" -> i)
    case Val.VCell(i) => ujson.Obj("t" -> "cell", "id" -> i)
    case Val.VMapRef(i) => ujson.Obj("t" -> "mapref", "id" -> i)
    case Val.VSetter(i) => ujson.Obj("t" -> "setter", "id" -> i)
    case Val.VLocal(i) => ujson.Obj("t" -> "local", "id" -> i)
    case Val.VHs(i) => ujson.Obj("t" -> "hs", "id" -> i)
    case Val.VDq(i) => ujson.Obj("t" -> "dq", "id" -> i)
    case Val.VPq(i) => ujson.Obj("t" -> "pq", "id" -> i)

  // --------------------------------------------------------------- programs

  private enum Kind:
    case V, P

  private type Scope = Map[String, Kind]

  private def atom(j: Value, scope: Scope, ctx: String): Atom = j match
    case o: ujson.Obj if o.value.get("t").contains(ujson.Str("var")) =>
      keys(o.value, Set("t", "x"), ctx)
      val x = str(field(o.value, "x", ctx), s"$ctx.x")
      scope.get(x) match
        case Some(Kind.V) => Atom.Var(x)
        case Some(Kind.P) => fail(s"$ctx: '$x' is a poll, not a value")
        case None => fail(s"$ctx: unbound variable '$x'")
    case _ => Atom.Lit(decodeVal(j))

  /** Ops of format v1 (a decode error in a v0 case). */
  val V1Ops: Set[String] =
    Set("syncStep", "timeout", "timeoutTo", "queueNew", "queueOffer", "queueTake", "queueTryTake",
      "allocatedCase", "rPure", "rEval", "rMake", "rFlatMap")
  private val ResOps = Set("rPure", "rEval", "rMake", "rFlatMap", "rBoth", "rThrow", "rGuaranteeCase")

  /** Ops of format v2 (a decode error in a v0 or v1 case). */
  val V2Ops: Set[String] = Set("race", "raceOutcome", "both", "bothOutcome", "guarantee", "bracket", "bracketCase",
    "bracketFull", "memoize", "memoGet", "rUse", "rAllocated", "rBoth",
    "parTraverseN", "qNew", "qOffer", "qTryOffer", "qTake", "qTryTake", "qSize", "qTryTakeN",
    // Phase 7, track S
    "semNew", "semAcquireN", "semReleaseN", "semTryAcquireN", "semAvailable", "semCount", "semPermit",
    "mutexNew", "mutexLock",
    // Phase 7, track L
    "cdlNew", "cdlRelease", "cdlAwait", "cbNew", "cbAwait",
    // Phase 7, track V
    "supUse", "supervise",
    // Phase 7, track P7D
    "dUse", "dSubmit", "dForget", "dCancel", "dPoll",
    // Phase 7, track A
    "acOf", "acEmpty", "acGet", "acSet", "acGetAndSet", "acModify", "acUpdate", "acGetAndUpdate",
    "acUpdateAndGet", "acEvalModify", "acEvalUpdate", "acEvalGetAndUpdate", "acEvalUpdateAndGet",
    // Phase 7, track H
    "hsUse", "hsSwap", "hsGet", "hsClear",
    // Phase 7, track D
    "dqNew", "pqNew",
    // Phase 7, track M
    "mrNew", "mrSetter", "mrGet", "mrSet", "mrGetAndSet", "mrUpdate", "mrModify", "mrTryUpdate",
    "mrTryModify", "mrAccess", "mrGetAndUpdate", "mrUpdateAndGet", "mrModifyState", "mrTryModifyState",
    "mrUnsetKey", "mrSetKeyValue", "mrGetAndSetKeyValue", "mrUpdateKeyValueIfSet", "mrModifyKeyValueIfSet",
    // Phase 8, track N4
    "localNew",
    // Phase 8, track N5
    "rThrow",
    // Phase 8, track N6
    "rGuaranteeCase") ++ DqOps ++ PqOps ++ LocalOps

  /** The `Dequeue` operations (format v2, track D), by index (`DOp.idx` of `Std/Dequeue.lean`);
    * `tools/Difftest/Prog.lean` `dqOpNames`. */
  lazy val DqOps: List[String] = List("dqOfferBack", "dqOfferFront", "dqTryOfferBack", "dqTryOfferFront",
    "dqTakeBack", "dqTakeFront", "dqTryTakeBack", "dqTryTakeFront", "dqReverse", "dqSize",
    "dqTryOfferBackN", "dqTryOfferFrontN", "dqTryTakeBackN", "dqTryTakeFrontN")

  /** The `PQueue` operations (format v2, track D), by index (`POp.idx` of `Std/PQueue.lean`). */
  lazy val PqOps: List[String] = List("pqOffer", "pqTryOffer", "pqTake", "pqTryTake", "pqSize", "pqTryOfferN", "pqTryTakeN")

  /** The `MapRef` operations (format v2, track M), by operation index (`mrOpNames` in
    * `tools/Difftest/Prog.lean`). */
  val MrOps: List[String] = List("mrGet", "mrSet", "mrGetAndSet", "mrUpdate", "mrModify", "mrTryUpdate",
    "mrTryModify", "mrAccess", "mrGetAndUpdate", "mrUpdateAndGet", "mrModifyState", "mrTryModifyState",
    "mrUnsetKey", "mrSetKeyValue", "mrGetAndSetKeyValue", "mrUpdateKeyValueIfSet", "mrModifyKeyValueIfSet")
  val MrFnOps: Set[Int] = Set(3, 4, 5, 6, 8, 9, 10, 11, 15, 16)
  val MrArgOps: Set[Int] = Set(1, 2, 13, 14)

  /** The `IOLocal` operations (format v2, Phase 8 track N4), by index (`IOLocal.opIO` of
    * `Model/IOLocal.lean`). */
  lazy val LocalOps: List[String] = List("localGet", "localSet", "localReset", "localUpdate", "localModify",
    "localGetAndSet", "localGetAndReset")

  /** The queue kinds of `qNew` (format v2, track Q); `Prog.qKinds` in `tools/Difftest/Prog.lean`. */
  val QKinds: List[String] = List("bounded", "dropping", "circularBuffer", "synchronous", "unbounded",
    "boundedConc", "unboundedConc", "droppingConc")

  /** Reject a v2 op anywhere in `j` (a case of format v0 or v1). */
  private def checkNoV2(j: Value): Unit = j match
    case o: ujson.Obj =>
      o.value.get("op") match
        case Some(ujson.Str(op)) if V2Ops.contains(op) => fail(s"op '$op': not in format v0/v1 (use \"v\":2)")
        case _ => ()
      o.value.valuesIterator.foreach(checkNoV2)
    case ujson.Arr(xs) => xs.foreach(checkNoV2)
    case _ => ()

  /** Decode a closed program. `syncStep` is allowed only here, at the root. */
  def decodeProg(j: Value, version: Long = FormatVersion): Prog =
    val v1 = version >= 1
    if version < 2 then checkNoV2(j)
    val ver = version
    obj(j, "prog").get("op") match
      case Some(ujson.Str("syncStep")) if v1 =>
        val o = obj(j, "prog")
        keys(o, Set("op", "e", "limit"), "op 'syncStep'")
        val limit = nat(field(o, "limit", "op 'syncStep'"), "op 'syncStep'.limit")
        if limit > MaxLimit then fail(s"op 'syncStep'.limit: more than Int.MaxValue: $limit")
        Prog.SyncStep(prog(field(o, "e", "op 'syncStep'"), Map.empty, ver), limit.toInt)
      case _ => prog(j, Map.empty, ver)

  private def opOf(j: Value, ver: Long): (collection.Map[String, Value], String) =
    val o = obj(j, "prog")
    val op = str(field(o, "op", "prog"), "prog.op")
    if ver < 1 && V1Ops.contains(op) then fail(s"op '$op': not in format v0 (use \"v\":1)")
    if ver < 2 && V2Ops.contains(op) then fail(s"op '$op': not in format v$ver (use \"v\":2)")
    (o, op)

  /** A resource position (format v1). `kPos`: the `k` of an `rFlatMap` or a branch of an
    * `rGuaranteeCase` (the places of `rThrow`). */
  private def res(j: Value, scope: Scope, v1: Long, kPos: Boolean = false): Res =
    val (o, op) = opOf(j, v1)
    val ctx = s"op '$op'"
    def only(ks: String*) = keys(o, Set("op") ++ ks, ctx)
    def s(k: String) = str(field(o, k, ctx), s"$ctx.$k")
    op match
      case "rPure" => only("v"); Res.RPure(atom(field(o, "v", ctx), scope, s"$ctx.v"))
      case "rEval" => only("e"); Res.REval(prog(field(o, "e", ctx), scope, v1))
      case "rMake" =>
        only("acq", "x", "rel"); val x = s("x")
        Res.RMake(prog(field(o, "acq", ctx), scope, v1), x, prog(field(o, "rel", ctx), scope + (x -> Kind.V), v1))
      case "rFlatMap" =>
        only("res", "x", "k"); val x = s("x")
        Res.RFlatMap(res(field(o, "res", ctx), scope, v1), x, res(field(o, "k", ctx), scope + (x -> Kind.V), v1, kPos = true))
      case "rBoth" => only("a", "b"); Res.RBoth(res(field(o, "a", ctx), scope, v1), res(field(o, "b", ctx), scope, v1))
      case "rThrow" =>
        only("code")
        if !kPos then fail(s"$ctx: only as the k of an rFlatMap or a branch of rGuaranteeCase")
        Res.RThrow(nat(field(o, "code", ctx), s"$ctx.code"))
      case "rGuaranteeCase" =>
        only("res", "succ", "other")
        Res.RGuaranteeCase(res(field(o, "res", ctx), scope, v1), res(field(o, "succ", ctx), scope, v1, kPos = true),
          res(field(o, "other", ctx), scope, v1, kPos = true))
      case _ => fail(s"$ctx: not a resource op (expected rPure, rEval, rMake, rFlatMap, rBoth, rThrow or rGuaranteeCase)")

  private def prog(j: Value, scope: Scope, v1: Long): Prog =
    val (o, op) = opOf(j, v1)
    val ctx = s"op '$op'"
    def only(ks: String*) = keys(o, Set("op") ++ ks, ctx)
    def p(k: String, s: Scope = scope) = prog(field(o, k, ctx), s, v1)
    def a(k: String) = atom(field(o, k, ctx), scope, s"$ctx.$k")
    def n(k: String) = nat(field(o, k, ctx), s"$ctx.$k")
    def s(k: String) = str(field(o, k, ctx), s"$ctx.$k")
    def tag = o.get("tag").map(nat(_, s"$ctx.tag")).getOrElse(0L)
    def fn(k: String) =
      val i = n(k)
      if i >= UserFns.size then fail(s"$ctx.$k: unknown user function $i")
      i.toInt
    op match
      case "pure" => only("v"); Prog.Pure(a("v"))
      case "raise" => only("code"); Prog.Raise(n("code"))
      case "delay" =>
        only("fn", "arg")
        Prog.Delay(fn("fn"), o.get("arg").fold(Atom.Lit(Val.VUnit))(atom(_, scope, s"$ctx.arg")))
      case "bind" =>
        only("x", "e", "k"); val x = s("x")
        Prog.Bind(x, p("e"), p("k", scope + (x -> Kind.V)))
      case "seq" =>
        only("ps")
        field(o, "ps", ctx) match
          case ujson.Arr(ps) if ps.nonEmpty => Prog.Seq(ps.toList.map(prog(_, scope, v1)))
          case x => fail(s"$ctx.ps: expected a non-empty array, got $x")
      case "map" => only("e", "fn"); Prog.Map(p("e"), fn("fn"))
      case "handleErrorWith" =>
        only("e", "x", "k"); val x = s("x")
        Prog.HandleErrorWith(p("e"), x, p("k", scope + (x -> Kind.V)))
      case "attempt" => only("e"); Prog.Attempt(p("e"))
      case "uncancelable" =>
        only("poll", "body"); val q = s("poll")
        Prog.Uncancelable(q, p("body", scope + (q -> Kind.P)))
      case "poll" =>
        only("poll", "e"); val q = s("poll")
        if !scope.get(q).contains(Kind.P) then fail(s"$ctx: '$q' is not a bound poll")
        Prog.Poll(q, p("e"))
      case "onCancel" => only("e", "fin", "tag"); Prog.OnCancel(p("e"), p("fin"), tag)
      case "guaranteeCase" =>
        only("e", "x", "fin", "tag"); val x = s("x")
        Prog.GuaranteeCase(p("e"), x, p("fin", scope + (x -> Kind.V)), tag)
      case "canceled" => only(); Prog.Canceled
      case "cede" => only(); Prog.Cede
      case "never" => only(); Prog.Never
      case "start" => only("e"); Prog.Start(p("e"))
      case "join" => only("f"); Prog.Join(a("f"))
      case "cancel" => only("f"); Prog.Cancel(a("f"))
      case "racePair" => only("a", "b"); Prog.RacePair(p("a"), p("b"))
      case "sleep" => only("ms"); Prog.Sleep(n("ms"))
      case "refNew" => only("v"); Prog.RefNew(a("v"))
      case "refGet" => only("r"); Prog.RefGet(a("r"))
      case "refSet" => only("r", "v"); Prog.RefSet(a("r"), a("v"))
      case "refModify" => only("r", "fn"); Prog.RefModify(a("r"), fn("fn"))
      case "deferredNew" => only(); Prog.DeferredNew
      case "deferredGet" => only("d"); Prog.DeferredGet(a("d"))
      case "deferredComplete" => only("d", "v"); Prog.DeferredComplete(a("d"), a("v"))
      case "async" =>
        only("cbs", "fin", "tag")
        val cbs = field(o, "cbs", ctx) match
          case ujson.Arr(cs) => cs.toList.map(cb)
          case x => fail(s"$ctx.cbs: expected an array, got $x")
        Prog.Async(cbs, o.get("fin").map(prog(_, scope, v1)), tag)
      case "case" =>
        only("on", "l", "lk", "r", "rk"); val l = s("l"); val r = s("r")
        Prog.Case(a("on"), l, p("lk", scope + (l -> Kind.V)), r, p("rk", scope + (r -> Kind.V)))
      case "split" =>
        only("on", "a", "b", "k"); val x = s("a"); val y = s("b")
        Prog.Split(a("on"), x, y, p("k", scope + (x -> Kind.V) + (y -> Kind.V)))
      case "timeout" => only("e", "ms"); Prog.Timeout(p("e"), n("ms"))
      case "timeoutTo" => only("e", "ms", "fb"); Prog.TimeoutTo(p("e"), n("ms"), p("fb"))
      case "queueNew" => only(); Prog.QueueNew
      case "queueOffer" => only("q", "v"); Prog.QueueOffer(a("q"), a("v"))
      case "queueTake" => only("q"); Prog.QueueTake(a("q"))
      case "queueTryTake" => only("q"); Prog.QueueTryTake(a("q"))
      case "allocatedCase" => only("res"); Prog.AllocatedCase(res(field(o, "res", ctx), scope, v1))
      case "race" => only("a", "b"); Prog.Race(p("a"), p("b"))
      case "raceOutcome" => only("a", "b"); Prog.RaceOutcome(p("a"), p("b"))
      case "both" => only("a", "b"); Prog.Both(p("a"), p("b"))
      case "bothOutcome" => only("a", "b"); Prog.BothOutcome(p("a"), p("b"))
      // ---- format v2
      case "guarantee" => only("e", "fin", "tag"); Prog.Guarantee(p("e"), p("fin"), tag)
      case "bracket" =>
        only("acq", "x", "use", "rel", "tag"); val x = s("x")
        Prog.Bracket(p("acq"), x, p("use", scope + (x -> Kind.V)), p("rel", scope + (x -> Kind.V)), tag)
      case "bracketCase" =>
        only("acq", "x", "use", "y", "rel", "tag"); val x = s("x"); val y = s("y")
        Prog.BracketCase(p("acq"), x, p("use", scope + (x -> Kind.V)), y,
          p("rel", scope + (x -> Kind.V) + (y -> Kind.V)), tag)
      case "bracketFull" =>
        only("poll", "acq", "x", "use", "y", "rel", "tag"); val q = s("poll"); val x = s("x"); val y = s("y")
        Prog.BracketFull(q, p("acq", scope + (q -> Kind.P)), x, p("use", scope + (x -> Kind.V)), y,
          p("rel", scope + (x -> Kind.V) + (y -> Kind.V)), tag)
      // ---- format v2 (track M)
      case "memoize" => only("e"); Prog.Memoize(p("e"))
      case "memoGet" => only("m"); Prog.MemoGet(a("m"))
      case "rUse" =>
        only("res", "x", "k"); val x = s("x")
        Prog.RUse(res(field(o, "res", ctx), scope, v1), x, p("k", scope + (x -> Kind.V)))
      case "rAllocated" =>
        only("res", "x", "k"); val x = s("x")
        Prog.RAllocated(res(field(o, "res", ctx), scope, v1), x, p("k", scope + (x -> Kind.V)))
      // ---- format v2 (batch 6.3)
      case "parTraverseN" =>
        only("n", "xs", "x", "f"); val x = s("x")
        val k = n("n")
        if k < 1 || k > 1000 then fail(s"$ctx.n: expected 1..1000, got $k")
        val xs = field(o, "xs", ctx) match
          case ujson.Arr(vs) => vs.toList.map(atom(_, scope, s"$ctx.xs"))
          case v => fail(s"$ctx.xs: expected an array, got $v")
        Prog.ParTraverseN(k.toInt, xs, x, p("f", scope + (x -> Kind.V)))
      // ---- format v2 (Phase 7, track Q)
      case "qNew" =>
        only("kind", "cap"); val k = s("kind"); val cap = n("cap")
        if !QKinds.contains(k) then fail(s"$ctx.kind: unknown queue kind '$k'")
        if cap > Int.MaxValue then fail(s"$ctx.cap: at most ${Int.MaxValue}")
        if Set("dropping", "circularBuffer", "boundedConc", "droppingConc").contains(k) && cap == 0 then
          fail(s"$ctx.cap: $k needs cap >= 1")
        Prog.QNew(k, cap.toInt)
      case "qOffer" => only("q", "v"); Prog.QOffer(a("q"), a("v"))
      case "qTryOffer" => only("q", "v"); Prog.QTryOffer(a("q"), a("v"))
      case "qTake" => only("q"); Prog.QTake(a("q"))
      case "qTryTake" => only("q"); Prog.QTryTake(a("q"))
      case "qSize" => only("q"); Prog.QSize(a("q"))
      case "qTryTakeN" =>
        only("q", "n")
        val k = nat(field(o, "n", ctx), s"$ctx.n")
        if k > Int.MaxValue then fail(s"$ctx.n: too large")
        Prog.QTryTakeN(a("q"), k.toInt)
      // ---- format v2 (Phase 7, track S)
      case "semNew" => only("n"); Prog.SemNew(n("n"))
      case "semAcquireN" => only("s", "n"); Prog.SemAcquireN(a("s"), n("n"))
      case "semReleaseN" => only("s", "n"); Prog.SemReleaseN(a("s"), n("n"))
      case "semTryAcquireN" => only("s", "n"); Prog.SemTryAcquireN(a("s"), n("n"))
      case "semAvailable" => only("s"); Prog.SemAvailable(a("s"))
      case "semCount" => only("s"); Prog.SemCount(a("s"))
      case "semPermit" => only("s", "e"); Prog.SemPermit(a("s"), p("e"))
      case "mutexNew" => only(); Prog.MutexNew
      case "mutexLock" => only("m", "e"); Prog.MutexLock(a("m"), p("e"))
      // ---- format v2 (Phase 7, track L)
      case "cdlNew" | "cbNew" =>
        only("n")
        val k = n("n")
        if k < 1 || k > 1000 then fail(s"$ctx.n: expected 1..1000, got $k")
        if op == "cdlNew" then Prog.CdlNew(k.toInt) else Prog.CbNew(k.toInt)
      case "cdlRelease" => only("l"); Prog.CdlRelease(a("l"))
      case "cdlAwait" => only("l"); Prog.CdlAwait(a("l"))
      case "cbAwait" => only("b"); Prog.CbAwait(a("b"))
      // ---- format v2 (Phase 7, track V)
      case "supUse" =>
        only("aw", "rs", "cv", "x", "k"); val x = s("x")
        def flag(k: String): Boolean = field(o, k, ctx) match
          case ujson.Bool(b) => b
          case _ => fail(s"$ctx.$k: expected a boolean")
        Prog.SupUse(flag("aw"), flag("rs"), flag("cv"), x, p("k", scope + (x -> Kind.V)))
      case "supervise" => only("s", "e"); Prog.Supervise(a("s"), p("e"))
      // ---- format v2 (Phase 7, track P7D)
      case "dUse" =>
        only("par", "aw", "x", "k"); val x = s("x")
        def flag(k: String): Boolean = field(o, k, ctx) match
          case ujson.Bool(b) => b
          case _ => fail(s"$ctx.$k: expected a boolean")
        Prog.DUse(flag("par"), flag("aw"), x, p("k", scope + (x -> Kind.V)))
      case "dSubmit" => only("d", "e"); Prog.DSubmit(a("d"), p("e"))
      case "dForget" => only("d", "e"); Prog.DForget(a("d"), p("e"))
      case "dCancel" => only("f"); Prog.DCancel(a("f"))
      case "dPoll" => only("f"); Prog.DPoll(a("f"))
      // ---- format v2 (Phase 7, track A)
      case "acOf" =>
        only("k", "v")
        val k = nat(field(o, "k", ctx), s"$ctx.k")
        if k > 1 then fail(s"$ctx.k: expected 0 or 1")
        Prog.AcOf(k.toInt, a("v"))
      case "acEmpty" => only(); Prog.AcEmpty
      case "acGet" => only("c"); Prog.AcGet(a("c"))
      case "acSet" | "acGetAndSet" => only("c", "v"); Prog.AcVal(op, a("c"), a("v"))
      case "acModify" | "acUpdate" | "acGetAndUpdate" | "acUpdateAndGet" => only("c", "fn"); Prog.AcFn(op, a("c"), fn("fn"))
      case "acEvalModify" | "acEvalUpdate" | "acEvalGetAndUpdate" | "acEvalUpdateAndGet" =>
        only("c", "x", "e"); val x = s("x")
        Prog.AcEval(op, a("c"), x, p("e", scope + (x -> Kind.V)))
      // ---- format v2 (Phase 7, track H)
      case "hsUse" =>
        val kind = field(o, "kind", ctx) match
          case ujson.Num(n) if n == n.floor && n >= 0 && n <= 3 => n.toInt
          case _ => fail(s"$ctx.kind: expected 0..3")
        val x = s("x")
        if kind == 0 || kind == 3 then
          only("kind", "res", "x", "k")
          Prog.HsUse(kind, Some(res(field(o, "res", ctx), scope, v1)), x, p("k", scope + (x -> Kind.V)))
        else
          only("kind", "x", "k")
          Prog.HsUse(kind, None, x, p("k", scope + (x -> Kind.V)))
      case "hsSwap" => only("h", "res"); Prog.HsSwap(a("h"), res(field(o, "res", ctx), scope, v1))
      case "hsGet" => only("h", "y", "e"); val y = s("y"); Prog.HsGet(a("h"), y, p("e", scope + (y -> Kind.V)))
      case "hsClear" => only("h"); Prog.HsClear(a("h"))
      // ---- format v2 (Phase 7, track D): the argument key is `v` (an element or a list) or `n`
      // (`tryTake*N`: a natural number, `0` = `None`)
      case "dqNew" | "pqNew" =>
        only("cap", "unb")
        val cap = nat(field(o, "cap", ctx), s"$ctx.cap")
        if cap > Int.MaxValue then fail(s"$ctx.cap: too large")
        val unb = nat(field(o, "unb", ctx), s"$ctx.unb")
        if unb > 1 then fail(s"$ctx.unb: expected 0 or 1")
        if op == "dqNew" then Prog.DqNew(cap.toInt, unb == 1) else Prog.PqNew(cap.toInt, unb == 1)
      case d if DqOps.contains(d) || PqOps.contains(d) =>
        val unit = Atom.Lit(Val.VUnit)
        val v =
          if Set("dqReverse", "dqSize", "dqTakeBack", "dqTakeFront", "dqTryTakeBack", "dqTryTakeFront",
              "pqTake", "pqTryTake", "pqSize").contains(d) then { only("q"); unit }
          else if d.endsWith("TakeBackN") || d.endsWith("TakeFrontN") || d == "pqTryTakeN" then
            only("q", "n")
            val n = nat(field(o, "n", ctx), s"$ctx.n")
            if n > Int.MaxValue then fail(s"$ctx.n: too large")
            Atom.Lit(Val.VNat(n))
          else { only("q", "v"); a("v") }
        if DqOps.contains(d) then Prog.DqOp(DqOps.indexOf(d), a("q"), v) else Prog.PqOp(PqOps.indexOf(d), a("q"), v)
      // ---- format v2 (Phase 7, track M)
      case "mrNew" =>
        val k = n("k")
        if k > 8 then fail(s"$ctx.k: expected 0..8")
        if k == 7 || k == 8 then
          only("k", "n")
          val sc = n("n")
          if sc > Int.MaxValue then fail(s"$ctx.n: at most ${Int.MaxValue}")
          Prog.MrNew(k.toInt, sc.toInt, Nil)
        else if k == 5 || k == 6 then
          only("k", "init")
          val es = field(o, "init", ctx) match
            case ujson.Arr(xs) => xs.toList.map { e =>
                val eo = e match
                  case ob: ujson.Obj => ob.value
                  case _ => fail(s"$ctx.init: expected an object")
                keys(eo, Set("k", "v"), s"$ctx.init")
                val kk = nat(field(eo, "k", ctx), s"$ctx.init.k")
                if kk > Int.MaxValue then fail(s"$ctx.init.k: at most ${Int.MaxValue}")
                (kk, atom(field(eo, "v", ctx), scope, s"$ctx.init.v"))
              }
            case _ => fail(s"$ctx.init: expected an array")
          if es.map(_._1).distinct.size != es.size then fail(s"$ctx.init: keys must be distinct")
          if es.size > 4 then fail(s"$ctx.init: at most 4 entries")
          Prog.MrNew(k.toInt, 0, es)
        else
          only("k"); Prog.MrNew(k.toInt, 0, Nil)
      // ---- format v2 (Phase 8, track N4)
      case "localNew" => only("v"); Prog.LocalNew(a("v"))
      case lo if LocalOps.contains(lo) =>
        val i = LocalOps.indexOf(lo)
        if i == 1 || i == 5 then { only("l", "v"); Prog.LocalOp(i, a("l"), a("v"), 0) }
        else if i == 3 || i == 4 then { only("l", "fn"); Prog.LocalOp(i, a("l"), Atom.Lit(Val.VUnit), fn("fn")) }
        else { only("l"); Prog.LocalOp(i, a("l"), Atom.Lit(Val.VUnit), 0) }
      case "mrAccess" =>
        val d = o.get("d").map(atom(_, scope, s"$ctx.d"))
        only(Seq("m", "k", "x", "s", "e") ++ (if d.isDefined then Seq("d") else Seq())*)
        val x = s("x"); val st = s("s")
        Prog.MrAccess(a("m"), a("k"), d, x, st, p("e", scope + (x -> Kind.V) + (st -> Kind.V)))
      case mr if MrOps.contains(mr) =>
        val i = MrOps.indexOf(mr)
        val d = o.get("d").map { x =>
          if i > 11 then fail(s"$ctx.d: not for $op")
          atom(x, scope, s"$ctx.d")
        }
        val dk = if d.isDefined then Seq("d") else Seq()
        if MrFnOps.contains(i) then
          only(Seq("m", "k", "fn") ++ dk*); Prog.MrFn(op, a("m"), a("k"), d, fn("fn"))
        else if MrArgOps.contains(i) then
          only(Seq("m", "k", "v") ++ dk*); Prog.MrVal(op, a("m"), a("k"), d, Some(a("v")))
        else
          only(Seq("m", "k") ++ dk*); Prog.MrVal(op, a("m"), a("k"), d, None)
      case "mrSetter" => only("s", "v"); Prog.MrSetter(a("s"), a("v"))
      case "syncStep" => fail(s"$ctx: only at the root of a program")
      case r if ResOps.contains(r) => fail(s"$ctx: a resource op outside a resource position")
      case _ => fail(s"unknown op '$op'")

  private def cb(j: Value): CbCall =
    val o = obj(j, "callback")
    keys(o, Set("when", "ok", "err"), "callback")
    val when = str(field(o, "when", "callback"), "callback.when") match
      case "sync" => When.Sync
      case "later" => When.Later
      case w => fail(s"callback.when: expected sync or later, got '$w'")
    (o.get("ok"), o.get("err")) match
      case (Some(v), None) => CbCall(when, Right(decodeVal(v)))
      case (None, Some(c)) => CbCall(when, Left(nat(c, "callback.err")))
      case _ => fail("callback: give exactly one of 'ok' or 'err'")

  // ------------------------------------------------------------------ cases

  def decodeCase(j: Value): TestCase =
    val o = obj(j, "case")
    keys(o, Set("v", "id", "mode", "choices", "seed", "maxSteps", "runtime", "prog"), "case")
    val v = nat(field(o, "v", "case"), "case.v")
    if !Versions.contains(v) then fail(s"case.v: unsupported format version $v")
    val id = str(field(o, "id", "case"), "case.id")
    val mode = str(field(o, "mode", "case"), "case.mode") match
      case "replay" =>
        if o.contains("seed") then fail("case: 'seed' is only for mode testcontrol")
        val cs = o.get("choices") match
          case None => Nil
          case Some(ujson.Arr(cs)) => cs.toList.map(choice)
          case Some(x) => fail(s"case.choices: expected an array, got $x")
        Mode.Replay(cs)
      case "testcontrol" =>
        if o.contains("choices") then fail("case: 'choices' is only for mode replay")
        Mode.TestControlSeed(nat(field(o, "seed", "case"), "case.seed"))
      case m => fail(s"case.mode: unknown mode '$m'")
    val max = o.get("maxSteps").map(nat(_, "case.maxSteps").toInt).getOrElse(DefaultMaxSteps)
    // `runtime`: IORuntimeConfig thresholds, with the checks of IORuntimeConfig.scala:33-40.
    val runtime = o.get("runtime").map { r =>
      if o.contains("seed") then fail("case: 'runtime' is only for mode replay")
      val ro = obj(r, "case.runtime")
      keys(ro, Set("cancelationCheckThreshold", "autoYieldThreshold"), "case.runtime")
      val c = nat(field(ro, "cancelationCheckThreshold", "case.runtime"), "case.runtime.cancelationCheckThreshold")
      val a = nat(field(ro, "autoYieldThreshold", "case.runtime"), "case.runtime.autoYieldThreshold")
      if c == 0 || a <= 1 || a % c != 0 || a > MaxLimit then
        fail(s"case.runtime: invalid thresholds $c, $a")
      (c.toInt, a.toInt)
    }
    TestCase(id, mode, decodeProg(field(o, "prog", "case"), v), max, v.toInt, runtime)

  private def choice(j: Value): Choice = j match
    case ujson.Num(_) => Choice.Pick(nat(j, "choice").toInt)
    case o: ujson.Obj =>
      keys(o.value, Set("cancel"), "choice")
      Choice.CancelFiber(nat(field(o.value, "cancel", "choice"), "choice.cancel").toInt)
    case _ => fail(s"choice: expected a number or {\"cancel\":n}, got $j")
