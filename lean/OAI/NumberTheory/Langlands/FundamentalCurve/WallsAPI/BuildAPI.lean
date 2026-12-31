module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ProductSecants

/-!
# Existence of product systems
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac

open ArithmeticIntersections


/-- The product systems are well defined and satisfy secants. -/
class WallsAPI : Prop extends SecantAPI where
  valid {B : Base} [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid] : T.product.Valid

end OAI.NumberTheory.Langlands.FundamentalCurve
