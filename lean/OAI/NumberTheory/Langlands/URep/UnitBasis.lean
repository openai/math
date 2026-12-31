module

public import OAI.NumberTheory.Langlands.CompactUnitary

open Matrix
open scoped InnerProductSpace

public section
namespace OAI.NumberTheory.Langlands

/-- Change coordinates to obtain a `URep`. -/
theorem URep.exists_isometry
    {G : Type*} [Group G] [TopologicalSpace G]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (r : G →* Module.End ℂ E)
    (hc : ∀ x, Continuous (fun g ↦ r g x)) (hn : ∀ g x, ‖r g x‖ = ‖x‖) :
    ∃ (X : URep G) (e : E ≃ₗᵢ[ℂ] X.Space), ∀ g x, e (r g x) = X.act g (e x) := by
  let b := stdOrthonormalBasis ℂ E
  let ρ := (LinearMap.toMatrixAlgEquiv b.toBasis).toMonoidHom.comp r
  have hcont : Continuous ρ := by
    refine continuous_matrix fun i j ↦ ?_
    change Continuous (fun g ↦ (r g).toMatrix b.toBasis b.toBasis i j)
    simpa [LinearMap.toMatrix_apply, b.repr_apply_apply] using
      (continuous_const (y := b i)).inner (𝕜 := ℂ) (hc (b j))
  have hunit (g : G) : ρ g ∈ _root_.unitary _ := by
    let e : E ≃ₗᵢ[ℂ] E :=
      { toLinearMap := r g
        invFun := r g⁻¹
        left_inv x := by change (r g⁻¹ * r g) x = _; rw [← map_mul]; simp
        right_inv x := by change (r g * r g⁻¹) x = _; rw [← map_mul]; simp
        norm_map' := hn g }
    exact e.toMatrix_mem_unitaryGroup b b
  refine ⟨⟨_, ρ, hcont, hunit⟩, b.repr, fun g x ↦ ?_⟩
  change b.repr (r g x) = toLpLin 2 2 (ρ g) (b.repr x)
  have h (z : E) : ⇑(b.toBasis.repr z) = (b.repr z).ofLp := by ext i; simp
  rw [toLpLin_apply, ← h]
  change b.repr _ = WithLp.toLp _ ((r g).toMatrix b.toBasis b.toBasis *ᵥ _)
  rw [LinearMap.toMatrix_mulVec_repr, h, WithLp.toLp_ofLp]

end OAI.NumberTheory.Langlands
