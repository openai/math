module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Height
public import OAI.NumberTheory.Langlands.GeoFrobenius
public import OAI.NumberTheory.Langlands.FRep.Geometric

/-!
# DF:cor:10functional and DF:prop:core (central forms over a finite coefficient field)

Quantitative separation when de Rhamness fails. Both conclusions,
with and without specialization to geometric scales; no normalization
hypothesis on the form, nor semisimplicity of the representation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

open _root_.Filter

variable {p : ℕ} [Fact p.Prime]

/-- Analogous separation even specifying the geometric scales from DF:prop:core. -/
def SeparationOnScales (x : FinPlace ℚ → QpBar p) (S : Set (FinPlace ℚ)) : Prop :=
  ∃ (C f i : ℕ), 10 < C ∧ 1 ≤ f ∧ 1 ≤ i ∧ ∀ n : ℕ, i ≤ n → ∀ᶠ m : ℕ in atTop,
    let Y := (p : ℝ) ^ (20 * m)
    ∀ E : IntermediateField ℚ (QpBar p), FiniteDimensional ℚ E →
      Y / (i * Real.log Y) <
        ({ q : Nat.Primes |
          (q.val : ℝ) ∈ Set.Icc Y (2 * (p : ℝ)^f * Y) ∧
          ∃ v ∈ S, v.p = q ∧
            ∀ e ∈ E, Module.finrank ℚ E * (1 + weilHeight e) ≤ (n : ℝ) * m / i →
              1 / (p : ℝ) ^ (C * n * m) < ‖x v - e‖ } |>.ncard : ℝ)

namespace Central

variable {k G : Type} [Field k] [Group G] (X : FRep k G)

abbrev imageAlgebra : Subalgebra k (Module.End k X) := X.ρ.asAlgebraHom.range

def action : G →* imageAlgebra X :=
  X.ρ.codRestrict _ fun g => ⟨_, X.ρ.asAlgebraHom_of g⟩

structure Test (τ : imageAlgebra X →ₗ[k] k) : Prop where
  central : ∀ a b, τ (a * b) = τ (b * a)
  nondegenerate : ∀ b, (∀ a, τ (a * b) = 0) → b = 0

/-- Good places depending only on X. -/
def good (p : ℕ) (X : FRep k (AbsGal ℚ)) : Set (FinPlace ℚ) :=
  {v | v.p.val ≠ p ∧ X.UnramifiedAt v}

end Central

open Central

/-- Central form separation statements. -/
def CentralSeparation [PeriodRings] : Prop :=
  ∀ {p : ℕ} [Fact p.Prime]
    (L : IntermediateField ℚ_[p] (QpBar p)) [FiniteDimensional ℚ_[p] L]
    (X : FRep L (AbsGal ℚ)), X.IsContinuous → X.FinitelyRamified →
    ¬ (X.map L.val.toRingHom).Geometric →
    ∀ τ : imageAlgebra X →ₗ[L] L, Test X τ →
      let x : FinPlace ℚ → QpBar p := fun v => τ (action X v.aFrob)
      Separation x (good p X) ∧ SeparationOnScales x (good p X)

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
