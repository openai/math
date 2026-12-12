module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.Level

/-!
# Compact transfer for Siegel slices

Interface to the model existence proof.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets

open Exponential.Siegel

theorem GoodLevel.mono {g : ℕ} {D : Loc g} {Γ Δ : Level D}
    (hΓ : GoodLevel D Γ) (hle : Δ ≤ Γ) (hidx : Δ.relIndex Γ ≠ 0) :
    GoodLevel D Δ where
  commensurable := Subgroup.Commensurable.trans
    (show Δ.Commensurable Γ from
      ⟨⟨hidx⟩, ⟨by simp [Subgroup.relIndex_eq_one.mpr hle]⟩⟩)
    hΓ.commensurable
  hol γ h := hΓ.hol γ (hle h)
  free γ h := hΓ.free γ (hle h)
  cm γ h := hΓ.cm γ (hle h)

class CompactTransfer : Prop where
  transfer {g : ℕ} {D : Loc g} {Γ : Level D} (hΓ : GoodLevel D Γ)
    {K : Set (Mat g)} (hc : IsCompact K) (hs : ∀ τ ∈ K, IsSiegel τ) :
    ∃ L : Set (Dom D), IsCompact L ∧
      ∀ (τ : Dom D) (γ : Gamma g), γ.act τ.val ∈ K → ∃ e ∈ Γ, e τ ∈ L

  common {g : ℕ} {D E : Loc g} {Γ : Level D} (hΓ : GoodLevel D Γ)
    (h : loc E ⊆ loc D) (he : (loc E).Nonempty) :
    ∃ Δ : Level E, GoodLevel E Δ ∧
      ∀ e ∈ Δ, ∃ f ∈ Γ, ∀ τ, Set.inclusion h (e τ) = f (Set.inclusion h τ)

end OAI.NumberTheory.Transcendence.MixedTate.Jets
