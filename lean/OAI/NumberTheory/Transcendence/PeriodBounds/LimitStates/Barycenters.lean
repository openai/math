module

public import Mathlib.MeasureTheory.Integral.Average
public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Averaging
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Averages

/-!
# Barycenters as means
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates

open Filter Set
open scoped Alphabet unitInterval

variable [Digit] {ι : Type*} {B : Batch ι}

namespace AverageRule

open SurfaceEnergy MeasureTheory

variable [Arena.Facts]

def moment (B : Batch ι) {S : ι → Type*} [∀ i, MeasurableSpace (S i)]
    (p : ∀ i, Measure (S i)) [∀ i, IsProbabilityMeasure (p i)] :
    AverageRule B S where
  inhabited' i := nonempty_of_isProbabilityMeasure (p i)
  reg := IsL1 (p _)
  apply := bary (p _)
  reg_const := IsL1.const
  apply_const := bary_const _
  reg_comp hx g hg := hx.map
    (LipschitzWith.of_dist_le_mul (K := 1) (f := g) (by simpa using hg))
  caps_apply hx hc := Arena.caps_bary hx (ae_of_all _ hc)
  defect_apply hx hy f := (exists_integral_le (Arena.integrable_defect hx hy f)).imp fun _ h =>
    (Arena.defect_bary hx hy f).trans h
  length_apply hx hy := by
    rw [Arena.length_bary hx, Arena.length_bary hy,
      ← integral_sub (Arena.integrable_length hx) (Arena.integrable_length hy)]
    exact exists_integral_le ((Arena.integrable_length hx).sub (Arena.integrable_length hy))
