module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press.Boosts
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press.Capsule
public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.NumberTheory.Langlands.AF.Scales

/-!
# Press API

Slot assembly and capacity lift step for BPencil. Closure path `Press.Closure`, theorem
`PressAPI.proved`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press

open scoped Ac
open AlignCal Var

class PressAPI : Prop where
  pencil
    {M : ModeAlg} {τ : Type} {N C : Ac.{0}}
    [Tensor N] [Abel N] [Measured N] [TensorMeasured N]
    [Tensor C] [Abel C] [Measured C] [TensorMeasured C] [LengthComplete C]
    {S : Stage M N C} {κ : Fin 2 → ℝ} {Pro : Provenance C} {p : Signs τ N} :
    S.amp.toAF.Scales 1 → Signs.Closed p → HasCapsules p → Boosts S κ Pro p →
    BPencil S κ Pro

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press
