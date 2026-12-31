module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Heat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Engine.MeterEngine
public import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.Priced
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric

/-!
# Heat on valid engines: interface

Presence of an arithmetic engine yields heat comparison on split groves.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Shadow

class HaveHeat : Prop where
  heats {k : Type} [Field k] {G : Ground} {A : Arena G} {W : Wires A k}
      {P : Pool W.Live} {d : Model k P}
      {F : W.Frame d} {s : Scores A d.R}
      [W.Laws] [Scores.Play d s]
      {R : Arith} [R.Coherent] {e : W.Engine R}
      (h : F.Good s) (hv : e.Valid)
      (hp : (s.meter k).Priced) :
    F.Heats s
