import CatsEffectInLean.Props.Phase8.DispatcherValue
import CatsEffectInLean.Proofs.Phase7.DispatcherCommon
open CatsEffectInLean.Model CatsEffectInLean.Model.Codec CatsEffectInLean.Props.Phase7.Dispatcher CatsEffectInLean.Props.Phase8.DispatcherValue
open CatsEffectInLean.Proofs.Phase7.DispatcherCommon

def e7 : Err := { code := 7 }
def progs : Array IO := #[.pure (.nat 7), .pure .unit, .error e7, .cede, .sleep 1, .canceled,
  .map .cede (.rt .voidK), .map (.sleep 2) (.rt .voidK), .error { code := 9 }, .pure (.nat 3)]

def finalS (par : Bool) (n : Nat) (wc : Val) (x : Inp) (v : Nat) (cs : List PChoice) : Sched CounterMask × Nat := Id.run do
  let e := envV id x u
  let mut s : Sched CounterMask := Sched.init counterMaskModel (prog par true n wc x.ws.length v)
  let mut c := cs
  let mut k := 0
  for _ in [0:4000] do
    match s.halt with
    | some _ => break
    | none =>
      s := s.tickP {} counterMaskModel e (c.headD (.pick 0))
      c := c.tail
      k := k + 1
  return (s, k)

def main (args : List String) : IO Unit := do
  let N := args.headD "200" |>.toNat!
  let base := (args.getD 1 "0").toNat!
  let vs : List Nat := (args.drop 2).map String.toNat!
  let vs := if vs.isEmpty then [0] else vs
  for v in vs do
    let mut viol := 0
    let mut ndone := 0
    let mut nrec := 0
    let mut other := 0
    let mut fuelout := 0
    for i in [0:N] do
      let sd := base + i
      let y := nx (sd * 2654435761 + 1)
      let par := (y / 65536) % 2 == 1
      let y := nx y
      let k := 1 + (y / 65536) % 3
      let mut ws : List IO := []
      let mut yy := y
      for _ in [0:k] do
        yy := nx yy
        ws := ws ++ [progs.getD ((yy / 65536) % progs.size) (.pure .unit)]
      yy := nx yy
      let n := 1 + (yy / 65536) % 2
      yy := nx yy
      let wc := listV ((List.range 4).map fun t => .nat ((yy / 65536 + t) % 2))
      let x := valInp ws
      let cs := sched sd 800
      let (s, _) := finalS par n wc x v cs
      match s.halt with
      | some (.done _) =>
        ndone := ndone + 1
        for j in [0:k] do
          match resV s j with
          | some r =>
            nrec := nrec + 1
            if promOf s j != some r then viol := viol + 1
          | none => pure ()
      | none => fuelout := fuelout + 1
      | some h =>
        other := other + 1
        if other ≤ 5 then IO.println s!"seed {sd} par={par} ws={k} halt={repr h}"
    IO.println s!"v={v} runs={N} done={ndone} recorded={nrec} violations={viol} other_halt={other} fuel_out={fuelout}"
