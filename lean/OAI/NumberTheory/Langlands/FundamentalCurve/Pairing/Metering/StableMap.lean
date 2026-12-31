module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering
public import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.Stable

/-!
# Signature for compatibility of unary metering with stable height
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering

open CategoryTheory Forms
variable {k : Type} [Field k] [Points k] {K : Kit k} (m : Metering K)

/-- Stable height identification implements all meter markings. -/
def StableMap : Prop :=
  ∃ i : K.meter.St K.g.model →ₗᵢ[ℂ] K.H,
    ∀ {R : CommAlgCat.{0} k} {ρ : R →ₐ[k] K.R}, K.meter.Rational ρ → ∀ x,
      i (K.meter.v K.g.model ρ x) = m.vmap ρ x

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering
