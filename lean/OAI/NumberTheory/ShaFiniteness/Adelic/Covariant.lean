module

public import OAI.NumberTheory.ShaFiniteness.Adelic.Conjugate
import OAI.NumberTheory.ShaFiniteness.Green.Galois

/-!
# Covariant sections: closure properties
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.RankCircuits Real Module

namespace OAI.NumberTheory.ShaFiniteness

namespace Covariant

variable {X : Type*} {act : AutC → X → X}
  {K L : Amb} {f g : X → ℂ}

lemma mono (hf : Covariant act K f) (h : K ≤ L) : Covariant act L f :=
  fun σ hσ => hf σ (hσ.mono h)

lemma mul (hf : Covariant act K f) (hg : Covariant act K g) :
    Covariant act K (f*g) := by
  intro σ hσ x
  simp [hf σ hσ, hg σ hσ]

lemma add (hf : Covariant act K f) (hg : Covariant act K g) :
    Covariant act K (f+g) := by
  intro σ hσ x
  simp [hf σ hσ, hg σ hσ]

lemma sub (hf : Covariant act K f) (hg : Covariant act K g) :
    Covariant act K (f-g) := by
  intro σ hσ x
  simp [hf σ hσ, hg σ hσ]

lemma pow (hf : Covariant act K f) (n : ℕ) :
    Covariant act K (f^n) := by
  intro σ hσ x
  simp [hf σ hσ]

lemma smul (hf : Covariant act K f) {a : ℂ} (ha : a ∈ K) :
    Covariant act K (a • f) := by
  intro σ hσ x
  simp [hf σ hσ, hσ _ ha]

lemma conj_map (hf : Covariant act K f)
    (h : ∀ σ τ x, act (σ*τ) x = act σ (act τ x)) (σ : AutC) :
    Covariant act (K.map σ.toRingHom.toRatAlgHom) (conjFn act σ f) := by
  rw [covariant_iff_conj]
  intro τ hτ
  have hs : Fixes (σ⁻¹ * τ * σ) K := by
    intro z hz
    change σ.symm (τ (σ z)) = _
    exact σ.symm_apply_eq.mpr (hτ (σ z) ⟨z,hz,rfl⟩)
  rw [← conjFn_mul _ h, show τ*σ = σ * (σ⁻¹ * τ * σ) by group,
    conjFn_mul _ h, hf.conj hs]

end Covariant
end OAI.NumberTheory.ShaFiniteness
