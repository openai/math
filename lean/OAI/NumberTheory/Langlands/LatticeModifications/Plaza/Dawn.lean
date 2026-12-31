module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Reverse

/-!
Rebilling on inverse mask
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

set_option autoImplicit false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}

open _root_.MeasureTheory

section region

local notation "Region" => Set (Offset S.n k)
local notation "μ" => Offset.Haar S.n k S.b

/-- In particular for the continuous reading in `Season.exchange`. -/
theorem integrableOn_ae {Ω : Anchor.Plaque S} {E : Region}
    {L : Offset S.n k → ℂ}
    (cont : ContinuousOn L (closure (Ω : Region)))
    (h : E =ᵐ[μ] (Ω : Region)) :
    IntegrableOn L E μ := by
  rw [IntegrableOn, Measure.restrict_congr_set h]
  exact (cont.integrableOn_compact Ω.property.compact).mono_set subset_closure

variable [HaveLocale] {q : Nat.Primes} (l : S.Scope q)

theorem reverse_ae {Ω Ω' : Anchor.Plaque S} (h : (Ω : Region) =ᵐ[μ] (Ω' : Region)) :
    (reverse l Ω : Region) =ᵐ[μ] (reverse l Ω' : Region) := by
  let := invInvariant l
  exact (Measure.measurePreserving_inv μ).quasiMeasurePreserving.preimage_ae_eq h

theorem rebill {Ω : Anchor.Plaque S} {E : Region}
    {bill κ : ℂ} {L : Offset S.n k → ℂ}
    (h : E =ᵐ[μ] (Ω : Region))
    (hb : bill = κ * ∫ g in (reverse l Ω : Region), L g⁻¹ ∂μ) :
    bill = κ * ∫ g in E, L g ∂μ := by
  rw [hb, integral_reverse, setIntegral_congr_set h]

end region

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
