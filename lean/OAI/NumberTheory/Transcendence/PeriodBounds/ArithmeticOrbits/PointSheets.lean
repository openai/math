module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.WeightedSpread

/-!
# Constant sheet at a point

An interface to §§6–7.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits

open MarkedSystems ReturnBounds Filter

/-- Constant slip from a based map. -/
def spot {Z H : Hall} (f : Pass Z H) : Slip H where
  Z := Z
  pass := f
  σ := Empty
  port := {
    center := 0
    r := 1
    pos := zero_lt_one
    mark := fun _ => Z.zero
    continuous := continuousOn_const
    holo := fun _ _ _ => analyticAt_const
  }

/-- Both returns at a constant spot. -/
structure Steady : Prop where
  desk {K : IntermediateField ℚ ℂ} [Algebra.IsAlgebraic ℚ K] (D : Desk K) :
    Function.Surjective (algebraMap D.E D.A)
  still {Z H : Hall} (point : Function.Surjective (algebraMap Z.E Z.A))
    (f : Pass Z H) (hf : f.Pointed)
    (k : ℕ → ℝ) (grow : Tendsto k atTop atTop) :
    SlowCostSequence (fun _ => spot f) k ∧ ∀ α, 0 < α → Fine (fun _ => spot f) k α

end OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits
