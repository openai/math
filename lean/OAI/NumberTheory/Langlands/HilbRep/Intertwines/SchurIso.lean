module

public import OAI.NumberTheory.Langlands.HilbRep.Schur
public import OAI.NumberTheory.Langlands.HilbRep.Intertwines.Isometry

/-!
# Intertwiners from irreducible unitary representations

Such a nonzero map, with unitary target, is a multiple of an isometric embedding.
If the target is also irreducible, then the representations are isometrically isomorphic.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbRep.Intertwines

open scoped InnerProductSpace

variable {G : Type*} [Group G] [TopologicalSpace G]
  {π σ : HilbRep G} {L : π →L[ℂ] σ} (hl : π.Intertwines σ L)
  (hu : π.Unitary) (hs : σ.Unitary) (hi : π.Irred)

include hl hu hs hi

lemma norm_apply (x : π) : ‖L x‖ = ‖L‖ * ‖x‖ := by
  have := hi.nontrivial
  have ha : π.Intertwines π (L.adjoint.comp L) := (hl.adjoint hu hs).comp hl
  obtain ⟨c, hc⟩ := ha.exists_scalar hu hi
  have hcn := L.norm_adjoint_comp_self
  rw [hc, norm_smul, norm_one, mul_one] at hcn
  have h : ⟪L x, L x⟫_ℂ = ⟪x, c • x⟫_ℂ := by
    rw [← L.adjoint_inner_right]
    exact congrArg (inner ℂ x) (DFunLike.congr_fun hc x)
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow]
  simpa [hcn, sq] using congrArg norm h

lemma exists_isometry (hne : L ≠ 0) :
    ∃ e : π →ₗᵢ[ℂ] σ, π.Intertwines σ e ∧ ∀ x, L x = (‖L‖ : ℂ) • e x := by
  have hp : ‖L‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  let e : π →ₗᵢ[ℂ] σ := {
    toLinearMap := (‖L‖ : ℂ)⁻¹ • L.toLinearMap
    norm_map' x := by
      change ‖(‖L‖ : ℂ)⁻¹ • L x‖ = _
      rw [norm_smul, hl.norm_apply hu hs hi, norm_inv, Complex.norm_real, norm_norm,
        inv_mul_cancel_left₀ hp]
  }
  refine ⟨e, ?_, ?_⟩
  · intro g x
    change (‖L‖ : ℂ)⁻¹ • L (π.ρ g x) = σ.ρ g ((‖L‖ : ℂ)⁻¹ • L x)
    rw [map_smul, hl]
  · intro x
    exact (smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hp) (L x)).symm

lemma isIso_of_ne_zero (hir : σ.Irred) (hne : L ≠ 0) : π.IsIso σ := by
  have := hi.nontrivial
  obtain ⟨_, he, -⟩ := hl.exists_isometry hu hs hi hne
  exact he.isIso_of_isometry hir

end OAI.NumberTheory.Langlands.HilbRep.Intertwines
