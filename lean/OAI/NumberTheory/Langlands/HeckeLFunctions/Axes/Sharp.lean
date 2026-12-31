module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.Anchor
public import OAI.NumberTheory.Langlands.HeckeLFunctions.DetectsPair

/-!
# Sharpened detector
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Axes

open FundamentalCurve Forms Pairing

variable {k : Type} [Field k] [Points k] {K : Kit k} {n : ℕ}
    (X : Axes K n) (m : Metering K)

attribute [local instance low] InnerProductSpace.complexToReal

/-- Signature for detection plus the traceless two-leg estimate. -/
def Sharp : Prop :=
  ∀ {R : CommAlgCat.{0} k} (ρ : R →ₐ[k] X.d.R), (∀ x, X.s.rat (ρ x)) →
    Trop.ManyUnits k R → (∀ i, ∃ f, X.Tracks ρ i f) →
    ∃ a : X.Anchor m ρ, DetectsPair K.H.quat (X.price ρ) a.j.toContinuousLinearMap

variable {X m}

theorem Sharp.detection (h : X.Sharp m) : X.Detection m := by
  intro _ ρ r u e
  obtain ⟨a, -⟩ := h ρ r u e
  exact ⟨a⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Axes
