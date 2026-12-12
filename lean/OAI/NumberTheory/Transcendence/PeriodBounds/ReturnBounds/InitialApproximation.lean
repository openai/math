module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Approximation
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-!
# Starting the approximation

* `InitialCoordinates`: consequence just of separation along unbounded scales.
* `PadicBranch`: branch lemma with testing property at center.
* `StartArch`: any dyadic starting data will do.

This builds on the proof of the return bounds.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

open Filter

def InitialCoordinates : Prop :=
  ∀ {σ F : Type} [NormedField F] [CharZero F] {κ : ℝ} (_ : 0 < κ)
    {a : σ → F}, (∃ᶠ K in atTop, Separates a κ K) →
    ∀ (E : IntermediateField ℚ F) [Algebra.IsAlgebraic ℚ E],
      AlgebraicIndependent E a

def PadicBranch : Prop :=
  ∀ (p : ℕ) [Fact p.Prime]
    (σ : Type) [Fintype σ] (ι : Type) [Fintype ι] (idx : σ → ι)
    (s : Stage) (x : ι → ℂ_[p]) (κ : ℝ) (e : ℕ → Equations idx),
    Seed s x κ e →
    ∀ (L : IntermediateField ℚ ℂ_[p]) [FiniteDimensional ℚ L],
    ∃ (q err : ℕ → ℝ), s.Little q ∧ s.Faint err ∧
      ∃ δ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ᶠ n in atTop, (e n).Costs (q n) ∧
        ∃ z : Skin ℂ_[p] (e n), z.Respects L x ∧
          (Module.finrank ℚ z.E : ℝ) ≤ q n ∧
          Nonempty (FinSheet z x (s.k n) (err n)) ∧
          z.Tests (x ∘ idx) (s.k n) δ

def StartArch : Prop :=
  ∀ (σ : Type) [Fintype σ] [Nonempty σ] (ι : Type) [Fintype ι] (idx : σ → ι)
    (s : Stage) (x : ι → ℂ) (κ : ℝ) (e : ℕ → Equations idx),
    Seed s x κ e → s.Dyadic → StrictMono s.k →
    ∀ (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L],
    ∃ (f : ArchimedeanApproximation L x idx) (t : ℕ → ℕ), StrictMono t ∧
      f.κ = κ ∧ f.stage.k = s.k ∘ t ∧ f.eqs = e ∘ t

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
