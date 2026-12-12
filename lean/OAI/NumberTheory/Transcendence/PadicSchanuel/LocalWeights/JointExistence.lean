module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.PadicInstance
public import OAI.NumberTheory.Transcendence.Schanuel.Places.AlgebraicClosure

/-!
# Joint Archimedean and p-adic profile bounds

At a chosen prime p, the Archimedean and p-adic thermal prices satisfy
bounds from the same cold profile after restriction along the
specified embeddings of the algebraic numbers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel.Places.Coupling OAI.NumberTheory.Transcendence.Schanuel.Places

abbrev AdmissiblePadicPrice {p : ℕ} [Fact p.Prime] (P : NonarchimedeanPrice ℂ_[p] 1) (v : Profile)
    (σ : ℂ ≃ₐ[ℚ] ℂ_[p]) :=
  LocalProfileBound P v σ alpha

structure PadicProfilePrices (p : ℕ) [Fact p.Prime] (v : Profile) : Prop extends TightConic v where
  prices (σ : ℂ ≃ₐ[ℚ] ℂ_[p]) : ∃ P, AdmissiblePadicPrice P v σ
  weak {X : Type} [Fintype X] [Nonempty X] {L L' : Layout Plane X}
    {r : ℝ} (h : Move 1 L L' r) {x : X → ℂ} (hx : x ≠ 0)
    (integral : ∀ i, IsIntegral ℤ (x i)) :
    ∃ (σ : ℂ ≃ₐ[ℚ] ℂ_[p]) (P : NonarchimedeanPrice ℂ_[p] 1) (τ : Arch), AdmissiblePadicPrice P v σ ∧
      due v L L' x r ≤ P.log L (σ ∘ x) + Real.log (eu (τ ∘ x))

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel.Places.Coupling

def JointArchimedeanPadicPrices : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ v : Profile, Seed v ∧ PadicProfilePrices p v

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
