module

public import OAI.NumberTheory.Langlands.IndSpec.ArchIndDefs

/-! # Transformation of section inner products -/

public section

open scoped InnerProductSpace

namespace OAI.NumberTheory.Langlands.IndSpec

variable {G P M : Type} [Group G] [Group P] [Group M]
  [TopologicalSpace G] [TopologicalSpace M] {s : IndSpec G P M}

lemma sections_inner_transforms {τ : HilbRep M} (h : τ.Unitary)
    (f g : s.sections τ) (p : P) (x : G) :
    ⟪f.val (s.emb p * x), g.val (s.emb p * x)⟫_ℂ =
      (s.half p : ℂ) ^ 2 * ⟪f.val x, g.val x⟫_ℂ := by
  rw [f.property.2, g.property.2, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    ← mul_assoc, ← pow_two]
  let L : τ →ₗᵢ[ℂ] τ := ⟨(τ.ρ (s.proj p)).toLinearMap, h _⟩
  exact congrArg (_ * ·) (L.inner_map_map _ _)

end OAI.NumberTheory.Langlands.IndSpec
