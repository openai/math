module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.DLGalois
public import OAI.NumberTheory.Langlands.FundamentalCurve.Splitting
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Projection
import OAI.NumberTheory.Langlands.WireSys.Model.IntervalSplit
import OAI.NumberTheory.Langlands.WireSys.AllSplitCompact

/-!
# DL Galois package
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}

theorem dLGalois [ProductCompactAPI] [ProductGaloisAPI] [ProductLawsAPI]
    [ProductSplittingAPI] [Transverse.BaseStrongAPI]
    [B.Valid] (T : Tower B) [T.Valid] (J : Type) [Finite J] :
    T.DLGalois J where
  toGaloisLaws := ProductGaloisAPI.laws T J
  classification := ProductCompactAPI.classification T
  split _ := (T.allSplit J).split_compact
  split_intervals M _ _ := by
    have := M.intervals_attained (T.transverse J)
    exact (M.intervals_allSplit (T.transverse J) (T.allSplit J)).split_compact

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
