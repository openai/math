module

public import OAI.NumberTheory.Langlands.LMS.Height.Rect

/-!
# Grid rule at regular exact heights

In probability units. For Paper 1 Q and Paper 7 Gaussian stages.
Consumer `[HaveGrid.{u,v}]` (row and place universes,
respectively); producer `haveGrid` in `.GridClosure`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LMS

universe u v

section

variable {C : Ac} [Tensor C] [Rows C] {G : LMS C} {I : Type*} {n : I → ℝ} {L : I → LMS C}
  {R : ∀ i, G.Solar (L i)}

/-- Exact grid rule for any finite set of reference adjustments. -/
def Height.Grid (H : G.Height n L R) : Prop :=
  ∀ (s : Finset I) ⦃A B⦄ (z : ∀ i, L i A) (w : ∀ i, L i B)
    ⦃x : G A⦄ ⦃y : G B⦄, IsLamp x → IsLamp y → H.d x ≠ ⊥ → H.d y ≠ ⊥ →
    let d' := H.adj s (fun i => (L i).mul (z i) (w i))
    let u : G (A * B) := G.mul x 0
    let v : G (A * B) := G.mul 0 y
    d' (u ⊓ v) = ↑(rk y) * H.adj s z x + ↑(rk x) * H.adj s w y ∧
      d' (u ⊓ v) + d' (u ⊔ v) = d' u + d' v

end

class HaveGrid : Prop where
  rect {C : Ac.{u}} [Tensor C] [Rows C] {G : LMS C} [G.Cone] [G.Pure]
      {I : Type v} {n : I → ℝ} {L : I → LMS C} {R : ∀ i, G.Solar (L i)}
      (H : G.Height n L R) (he : H.Exact) (hr : H.Regular) : H.Rect
  grid {C : Ac.{u}} [Tensor C] [Rows C] {G : LMS C} [G.Cone] [G.Pure]
      {I : Type v} {n : I → ℝ} {L : I → LMS C} {R : ∀ i, G.Solar (L i)}
      (H : G.Height n L R) (he : H.Exact) (hr : H.Regular) : H.Grid

end OAI.NumberTheory.Langlands.LMS
