module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.FlatHub
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.HubSpace
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.LinearFlat

/-!
# Flattening hub linearity
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Mirror

variable {I J : Type} (U : UFrame I) (V : UFrame J)
variable [Serre.Available.{0}]
variable (C : Ac.{0}) [Abel C] [Tensor C] [Measured C] [TensorMeasured C] [Space C] [SpaceTensor C]

lemma flatHub_linear : (flatHub U V C).Linear := by
  intro X a
  exact ((linear_q (pathPlan U _)).seq (linear_rankedFlat U _ _)) a X

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
