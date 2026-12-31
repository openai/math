module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Oasis.Fountain
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal.Diagonal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Oasis

open Filter AG ED ArithmeticIntersections Arith HeightFacts
open Division Section Section.Geo
open scoped Ac Topology


variable {I : Type} {U : UFrame I} {R S : Arith}

lemma diagonal_dew {p : Passage U (fun _ => R) S} {m : Map R S}
    (d : Diagonal p m) (s : Scalar R) (x) :
    m.cT.mapUnit (s x) = dew p (fun _ => s) x := by
  have h := d.mor R.unit R.unit (s x)
  rw [d.unit,Bridge.via_mor] at h
  change m.cT.unit.inv ≫ₐ dew p _ x ≫ₐ m.cT.unit.hom = m.cT.map (s x) at h
  rw [TFun.mapUnit,← h]
  simp

end OAI.NumberTheory.Langlands.FundamentalCurve.Oasis
