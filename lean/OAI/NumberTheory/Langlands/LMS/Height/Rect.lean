module

public import OAI.NumberTheory.Langlands.LMS.LMSHeightDefs
public import OAI.NumberTheory.Langlands.BTLamp

/-! # Rectangle inequality for weak heights -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LMS

variable {C : Ac} [Tensor C] [Rows C]
variable {G : LMS C} {I : Type*} {n : I → ℝ} {L : I → LMS C}
variable {R : ∀ i, G.Solar (L i)}

/-- Degree lower bound on rectangles. -/
def Height.Rect (H : G.Height n L R) : Prop :=
  ∀ ⦃A B⦄ ⦃x : G A⦄ ⦃y : G B⦄, IsLamp x → IsLamp y →
    ↑(rk y) * H.d x + ↑(rk x) * H.d y ≤ H.d (G.mul x 0 ⊓ G.mul 0 y)

end OAI.NumberTheory.Langlands.LMS
