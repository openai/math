module

public import OAI.NumberTheory.Langlands.RectangularProfile
import OAI.MeasureTheory.Langlands.FiniteHaarProbability

/-!
# Mass of colored bars
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Profile

open MeasureTheory.Langlands

variable {G : Type*} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]

theorem mass_colored (a b : ℝ) (s : Set G) (c : ℝ) :
    (colored a b s c).mass = max (b - a) 0 * (s.ncard / Nat.card G) * max c 0 := by
  rw [colored, mass_bar, haarProb_real]

theorem mass_single (a b : ℝ) (g : G) (c : ℝ) :
    (colored a b {g} c).mass = max (b - a) 0 / Nat.card G * max c 0 := by
  rw [colored, mass_bar, haarProb_real_singleton, ← div_eq_mul_inv]

end OAI.NumberTheory.Langlands.Profile

