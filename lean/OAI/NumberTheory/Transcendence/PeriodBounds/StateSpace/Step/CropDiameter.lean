module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Crop

/-!
# Finite cap diameter bounds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace BandLemmas

variable [Arena.Facts]
variable [Digit] {A : Arena}

lemma dist_anchor (t : Therm) {X : Type} [AddCommGroup X] [Alphabet X] {x : A X}
      (h : Arena.Caps t.l t.u x) (s : t.Span) :
    dist x (A.anchor X s) ≤ t.width * Real.sqrt (width X) := by
  let d : ℝ := s - t.l
  have d0 : 0 ≤ d := sub_nonneg.mpr s.prop.1
  have d1 : d ≤ t.width := sub_le_sub_right s.prop.2 _
  let l := A.length x - t.l * width X
  have l0 : 0 ≤ l := sub_nonneg.mpr (Arena.Lower.le_length h.lower)
  have l1 : l ≤ t.width * width X := by
    rw [Therm.width, sub_mul]
    exact sub_le_sub_right (Arena.Upper.length_le h.upper) _
  have w := width_nonneg X
  apply le_of_sq_le_sq _ (mul_nonneg t.width_nonneg (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt w, dist_comm,
    show (s : ℝ) = t.l + d by dsimp [d]; ring, ← A.shift_anchor, A.dist_shift_sq,
    A.length_anchor, dist_comm]
  unfold Therm.width at d1 l1 ⊢
  linear_combination h.dist_lower + mul_nonneg d0 l0 +
    mul_le_mul_of_nonneg_left l1 (sub_nonneg.mpr d1) +
    mul_nonneg (mul_nonneg d0 (sub_nonneg.mpr d1)) w

lemma defect_zero (t : Therm) {X : Type} [AddCommGroup X] [Alphabet X] {x : A X}
      (hx : Arena.Caps t.l t.u x) :
    Arena.D (A.anchor X t.l) x = 0 ∧ Arena.D x (A.anchor X t.u) = 0 := by
  exact ⟨Arena.defect_eq_zero_of_caps _ hx.lower (Arena.upper_anchor _ _),
    Arena.defect_eq_zero_of_caps _ (Arena.lower_anchor _ _) hx.upper⟩

lemma defect_diameter (t : Therm) {X : Type} [AddCommGroup X] {x y : A X}
      (hx : Arena.Caps t.l t.u x) (hy : Arena.Caps t.l t.u y) :
    Arena.D x y ≤ t.width * width X := by
  have lo := Arena.Lower.le_length (hx.lowOut hy).lower
  rw [min_self, Arena.length_lowOut] at lo
  unfold Therm.width
  linear_combination lo + Arena.Upper.length_le hx.upper

end BandLemmas

theorem DiameterLaw.of_prerequisites [Arena.Facts] : DiameterLaw where
  dist_anchor := BandLemmas.dist_anchor
  defect_diameter := BandLemmas.defect_diameter
  defect_zero := BandLemmas.defect_zero

end OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand
