module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductTower
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
public import OAI.NumberTheory.Langlands.WireSys.Compact

/-!
# Absolute splitting for products (interface)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac

open ArithmeticIntersections


/-- Absolute splitting (Lie targets, hence compact metrizable). -/
class ProductSplittingAPI : Prop where
  split {B : Base} [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid]
    (J : Type) [Finite J] : (T.prod J).AllSplit

theorem Tower.allSplit [ProductSplittingAPI]
    {B : Base} [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid]
    (J : Type) [Finite J] : (T.prod J).AllSplit :=
  ProductSplittingAPI.split T J

end OAI.NumberTheory.Langlands.FundamentalCurve
