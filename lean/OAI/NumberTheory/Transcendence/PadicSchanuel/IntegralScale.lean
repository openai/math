module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.GrowthScale

/-!
# An integral scale with a positive margin

The real scale controls growth estimates. Its integer values supply the arithmetic calibration.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel

open Filter

structure IntegralScale where
  U : Ultrafilter ℕ
  k : ℕ → ℕ
  k_large : ∀ n, 2 ≤ k n
  grows : Tendsto k U atTop
  a : ℝ
  a_pos : 0 < a
  a_lt : a < (1 / 10000 : ℝ)

abbrev IntegralScale.clock (d : IntegralScale) : GrowthScale ℕ where
  U := d.U
  k n := d.k n
  k_large n := by exact_mod_cast d.k_large n
  grows := tendsto_natCast_atTop_atTop.comp d.grows
  a := d.a
  a_pos := d.a_pos
  a_lt := d.a_lt

/-- Interval for the depth exponent of the ramp. -/
def GrowthScale.interval {I : Type} (c : GrowthScale I) : Set ℝ :=
  Set.Icc (1 - c.a / 4) (1 - c.a / 8)

lemma GrowthScale.interval_mem {I : Type} (c : GrowthScale I) {s : ℝ} (h : s ∈ c.interval) :
    1 - c.a / 4 ≤ s ∧ s ≤ 1 - c.a / 8 :=
  h

/-- Uniform activity floor from the thermal grid. -/
def GrowthScale.activity {I : Type} (c : GrowthScale I) : ℝ :=
  c.a / 48

lemma GrowthScale.activity_pos {I : Type} (c : GrowthScale I) : 0 < c.activity :=
  div_pos c.a_pos (by norm_num)

end OAI.NumberTheory.Transcendence.PadicSchanuel
