module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.LevelSt
public import OAI.NumberTheory.Langlands.LevelHeight

/-!
# Fullness criterion for arithmetic heights

This is an intermediate goal in identifying stable heights.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open Level Forms ED
attribute [local instance] InnerProductSpace.complexToReal

variable {B : Base} [B.R.NeutralTensor]
  (T : Tower B) [SecondCountableTopology T.K] [Points B.k] [Division]

/-- Lie exhaustion and rigidity at Lie levels. In `lie` one only even
needs an injection from the height space without completed forms. -/
structure Fullness : Prop where
  dense : Dense {v : (full : T.Level).St |
    ∃ (q : LieQuotient T.K) (w : (lie q).St), stIncl (le_full _) w = v}
  lie (q : LieQuotient T.K) (j : (T.motion q).height B.heightScalar false →ₗᵢ[ℂ] (lie q).St)
    (hj : ∀ z v, (lie q).stLeft z (j v) =
      j (((T.motion q).heightRep B.heightScalar false).ρ z v)) :
    Function.Surjective j
