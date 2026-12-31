module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid

/-!
# Input for the countability argument

A conjugacy class carrying each sufficiently large prime at each straight level.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Filter _root_.MeasureTheory

class HaveConj : Prop where
  tower {B : Base} [B.Valid] {T : Tower B} [T.Valid] (q : LieQuotient T.K) :
    ∀ᶠ p in cofinite, ∃ x, ∀ᵐ g ∂(T.motion q).law p, IsConj g x

end OAI.NumberTheory.Langlands.FundamentalCurve
