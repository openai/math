module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.Voice
public import OAI.NumberTheory.Langlands.QuaternionicBasic

/-! Apply J for a sign change. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Retune
open CategoryTheory Sites Forms

variable {k l : Type} [Field k] [Field l]

attribute [local instance low] InnerProductSpace.complexToReal

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def rotate : Bool → QuatStr V → V ≃ₗᵢ[ℝ] V
  | false, _ => .refl ℝ V
  | true, Q => Q.actJ

lemma rotate_smul (neg : Bool) (Q : QuatStr V) (z : ℂ) (x : V) :
    rotate neg Q (z • x) = twist neg z • rotate neg Q x := by
  cases neg
  · rfl
  · exact Q.J.map_smulₛₗ _ _

end OAI.NumberTheory.Langlands.FundamentalCurve.Retune
