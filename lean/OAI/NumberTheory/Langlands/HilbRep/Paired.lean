module

public import OAI.NumberTheory.Langlands.HilbRep.Basic
public import OAI.NumberTheory.Langlands.HilbRepOps

/-!
# Pairing Hilbert representations

We work with a pair of representations related by a perfect sesquilinear pairing
implemented by a linear isometric equivalence.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace OAI.NumberTheory.Langlands.HilbRep

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

/-- The representations are Hermitian contragredient via `e`. -/
def Paired (π σ : HilbRep G) (e : π ≃ₗᵢ[ℂ] σ) : Prop :=
  ∀ (g : G) (x : π) (y : σ), ⟪e (π.ρ g x), σ.ρ g y⟫_ℂ = ⟪e x, y⟫_ℂ

variable {π σ τ : HilbRep G} {e : π ≃ₗᵢ[ℂ] σ}

lemma Unitary.paired (h : π.Unitary) : π.Paired π (.refl ℂ π) := h.inner

namespace Paired

lemma inner_left (h : π.Paired σ e) (g : G) (x : π) (y : σ) :
    ⟪e (π.ρ g x), y⟫_ℂ = ⟪e x, σ.ρ g⁻¹ y⟫_ℂ := by
  rw [← h g x, σ.ρ_ρ_inv]

lemma inner_right (h : π.Paired σ e) (g : G) (x : π) (y : σ) :
    ⟪e x, σ.ρ g y⟫_ℂ = ⟪e (π.ρ g⁻¹ x), y⟫_ℂ := by
  rw [h.inner_left, inv_inv]

lemma symm (h : π.Paired σ e) : σ.Paired π e.symm := by
  intro g y x
  have hs (y : σ) (x : π) : ⟪e.symm y, x⟫_ℂ = starRingEnd ℂ ⟪e x, y⟫_ℂ := by
    rw [← e.inner_map_map, e.apply_symm_apply, inner_conj_symm]
  rw [hs, hs, h]

lemma comp (h : π.Paired σ e) (i : H →* G) (hi : Continuous i) :
    (π.comp i hi).Paired (σ.comp i hi) e := fun g => h (i g)

lemma pre (h : π.Paired σ e) {f : τ ≃ₗᵢ[ℂ] π} (hf : τ.Intertwines π f) :
    τ.Paired σ (f.trans e) := by
  intro g x y
  change ⟪e (f (τ.ρ g x)), σ.ρ g y⟫_ℂ = _
  rw [hf, h]
  rfl

lemma post (h : π.Paired σ e) {f : σ ≃ₗᵢ[ℂ] τ} (hf : σ.Intertwines τ f) :
    π.Paired τ (e.trans f) :=
  (h.symm.pre hf.symm).symm

lemma twist (h : π.Paired σ e) (χ ψ : G →ₜ* ℂˣ)
    (hχ : ∀ g, starRingEnd ℂ (χ g : ℂ) * (ψ g : ℂ) = 1) :
    (π.twist χ).Paired (σ.twist ψ) e := by
  intro g x y
  rw [twist_ρ, twist_ρ, map_smul, inner_smul_left, inner_smul_right,
    h, ← mul_assoc, hχ, one_mul]

end Paired

end OAI.NumberTheory.Langlands.HilbRep
