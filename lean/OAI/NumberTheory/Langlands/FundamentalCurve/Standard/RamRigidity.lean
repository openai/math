module

public import OAI.NumberTheory.Langlands.GaloisMap
public import OAI.NumberTheory.Langlands.FinPlace.Relative

/-!
# Interface: rigidity with unramifiedness
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard


/-- A continuous automorphism preserving the ramification loci of fields is inner.
The locus match is required whenever e matches the two open subgroups. -/
def RamRigidity : Prop :=
  ∀ e : AbsGal ℚ ≃ₜ* AbsGal ℚ,
    (∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
      (ι : ClosureHom ℚ F) (κ : ClosureHom ℚ E),
      (∀ g, g ∈ Set.range ι.galMap ↔ e g ∈ Set.range κ.galMap) →
      ∀ p : FinPlace ℚ, p.Unram F ↔ p.Unram E) →
    ∃ h : AbsGal ℚ, ∀ g, e g = h * g * h⁻¹

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
