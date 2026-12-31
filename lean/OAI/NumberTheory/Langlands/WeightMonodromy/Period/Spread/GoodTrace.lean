module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Setup
public import OAI.NumberTheory.Langlands.PlacesGalois
public import OAI.NumberTheory.Langlands.LocalFieldDegree

/-! # Arithmetic input to the period argument -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Spread

open _root_.NumberField Filter

variable (P : Spread)

/-- The actions are almost everywhere unramified. Frobenius traces at almost all
degree-one primes arise from the same algebraic integer of controlled house. -/
def GoodTrace : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ v : FinPlace P.F in cofinite,
    (∀ s, ∀ g ∈ AbsGal.inertia v.Comp, (P.sheet s).A (v.loc.galMap g) = 1) ∧
    (v.q.Prime → ∃ t : 𝓞 P.E,
      (∀ σ : P.E →+* ℂ, ‖σ t‖ ≤ C * (v.q : ℝ) ^ P.α) ∧
      ∀ s, ∀ g : AbsGal v.Comp, AbsGal.degree _ g = Multiplicative.ofAdd 1 →
        ((P.sheet s).A (v.loc.galMap g)).trace = (P.sheet s).codec.int t)
