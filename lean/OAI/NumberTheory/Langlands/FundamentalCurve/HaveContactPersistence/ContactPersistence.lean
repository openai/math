module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactHave
public import OAI.NumberTheory.Langlands.FundamentalCurve.Persistence

/-!
# Target: persistence of contact under strong base extension

At points corresponding by pulling back an evaluation.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith _root_.MeasureTheory

class HaveContactPersistence : Prop extends HaveLevelContact, TowerPersistenceAPI where
  persists {B B' : Base} [B.Valid] [B'.Valid] {T : Tower B} [T.Valid] (L : T.Level)
    {m : Map B.R B'.R} (h : m.Strong) (hp : B.Preserves B' m) (v)
    (e : (B'.compact v).Eval) :
    letI := T.map_valid h hp
    (L.map B' m).contact ((L.map B' m).compactPt v e) =
    (L.contact (L.compactPt v (m.eval (B.compact v) (B'.compact v) e))).map
      (TimeGroup.map (L.isoMap B' m : L.K →ₜ* _))

end OAI.NumberTheory.Langlands.FundamentalCurve
