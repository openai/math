module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Perfect
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Move.MovePremise

/-!
# Matching perfect observations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {x : I} {y : J} {X Y : B.R.N}
    (A : T.Atlas) [A.Valid] (e : T.Active x) (r : T.Active y) (m : Move T x y)

/-- A pair of subobjects having corresponding perfect observations
at each positive width. -/
def Twin (S : Sb (e.F.bundle X).obj) (U : Sb (r.F.bundle X).obj) : Prop :=
  ∀ ⦃w : ℝ⦄ (hw : 0 < w), ∃ p, Perfect A e 1 hw S p ∧
    Perfect A r (m.shift x) hw U (m.emb p)


end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
