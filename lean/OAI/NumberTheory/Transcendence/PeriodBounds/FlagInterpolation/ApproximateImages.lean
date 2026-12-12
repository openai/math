module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.InputData

/-!
# Hovering (definitions)

 One-sided, levelwise error criterion
for flag movement. Useful e.g. for either formulation of stability,
by near-identity changes or by projections, without a comparison
lemma for nearness on flag varieties.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Matrix

variable {Ω I J : Type*} {u : Ultrafilter Ω}
  (K : LogScale u) (ξ : Splits) (C : ℝ) (r : Fin 3)

/-- Mist with margin. -/
def Haze (x : UltraGerm u ℂ) : Prop := ∃ D : ℝ, C < D ∧ Mist K ξ D r x

def MarginError (E : Matrix J I (UltraGerm u ℂ)) : Prop := ∀ j i, Haze K ξ C r (E j i)

/-- Like Maps, allowing a (different) small error matrix for each step. -/
def ApproximateFlagImage [Fintype I] (F : Tape (UltraGerm u ℂ) I) (G : Tape (UltraGerm u ℂ) J)
    (M : Matrix J I (UltraGerm u ℂ)) : Prop :=
  ∀ p, ∃ E, MarginError K ξ C r E ∧ ∀ ⦃x⦄, x ∈ F p → (M + E) *ᵥ x ∈ G p

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
