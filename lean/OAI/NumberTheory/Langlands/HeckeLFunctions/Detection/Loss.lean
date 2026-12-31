module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointCore
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.AmbientStrict
import OAI.NumberTheory.Langlands.Ratio
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Debit

/-!
# Vanishing for unary operator losses
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Detection

open ArithmeticIntersections Arith FundamentalCurve
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  [SecondCountableTopology T.K] (L : T.Level)

/-- Unary losses are invisible at every point. Hence they pair to zero. -/
theorem loss [HavePointCore] [L.CoreScores] {X Y X' Y' : B.R.NG}
    {f : Mor X Y} {g : Mor X' Y'}
    (hf : L.wires.score.Strict f) (hg : L.wires.score.Strict g) :
    IsZeroA (((B.R.ofNG X).domain (B.R.ofNG Y) (B.R.ng.map f)).quot ⊗ₒ
     ((B.R.ofNG X').domain (B.R.ofNG Y') (B.R.ng.map g)).quot) := by
  have := (L.strict_ambient hf).rat.torsion_fee
  exact tensor_isZero_of_point _ _ (L.loss_invisible hg)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Detection
