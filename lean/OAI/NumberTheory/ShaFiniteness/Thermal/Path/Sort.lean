module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Path.Basic

/-!
## The sorting lemma for prediction

Tracks with low regret are close. Here regret is any nonnegative
submodular test with affine slope given by a valuation (up to an
additive threshold-dependent term). Proof by sorting two tests with
thresholds separated by t, then integrating.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Thermal

open MeasureTheory Filter OAI.NumberTheory.HeckeWeil.AR
variable {L : Type*} [Lattice L] [BoundedOrder L]
  (v : Val L) (X Y : Track L)

/-- Prediction error. -/
def error := ∫ z, v.d1 (X z) (Y z)

private def slip := ∫ z, v.gap (X z) (Y z)

lemma int_error : Integrable (fun z => v.d1 (X z) (Y z)) := X.cross Y _ (by simp) (by simp)

private lemma int_slip : Integrable (fun z => v.gap (X z) (Y z)) :=
  X.cross Y _ (by simp) (by simp)

lemma error_nn : 0 ≤ error v X Y := integral_nonneg fun _ => v.d1_nonneg ..

lemma error_symm : error v X Y = error v Y X :=
  integral_congr_ae (Eventually.of_forall fun _ => v.d1_comm ..)

@[simp] lemma error_self : error v X X = 0 := by simp [error]

lemma error_triangle (Z) : error v X Z ≤ error v X Y + error v Y Z := by
  unfold error
  rw [← integral_add (int_error ..) (int_error ..)]
  exact integral_mono (int_error ..) ((int_error ..).add (int_error ..))
    (fun _ => v.d1_triangle ..)

private lemma error_eq : error v X Y = slip v X Y + slip v Y X :=
  integral_add (int_slip ..) (int_slip ..)

private lemma slip_later {t : ℝ} (t0 : 0 ≤ t) :
    slip v X Y ≤ t * (v ⊤ - v ⊥) + slip v (X.later t) Y := by
  rw [← X.shift v t0, slip, slip, ← integral_add (int_slip ..) (int_slip ..)]
  exact integral_mono (int_slip ..) ((int_slip ..).add (int_slip ..))
    (fun _ => v.gap_triangle ..)

private lemma slip_le {t : ℝ} (t0 : 0 ≤ t) (h : ∀ z, X (z+t) ≤ Y z) :
    slip v X Y ≤ t * (v ⊤ - v ⊥) := by
  refine (slip_later v X Y t0).trans (add_le_of_nonpos_right ?_)
  exact integral_nonpos fun z => (v.gap_of_le (h z)).le

lemma error_interleave {t : ℝ} (t0 : 0 ≤ t)
    (h : ∀ z, X (z+t) ≤ Y z) (g : ∀ z, Y (z+t) ≤ X z) :
    error v X Y ≤ 2*t * (v ⊤ - v ⊥) := by
  rw [error_eq]
  linear_combination slip_le v X Y t0 h + slip_le v Y X t0 g

/-- Regret sorting assumptions. -/
structure Sorts (F : ℝ → L → ℝ) : Prop where
  nn z x : 0 ≤ F z x
  cont x : Continuous (fun z => F z x)
  sub z : Submod (F z)
  slope z t x y : F (z+t) x - F (z+t) y = (F z x - F z y) + t * (v x - v y)
  low : ∀ᶠ z in atBot, F z ⊤ = 0
  high : ∀ᶠ z in atTop, F z ⊥ = 0

namespace Sorts
variable {v} {F : ℝ → L → ℝ}

lemma integrable (s : Sorts v F) : Integrable (fun z => F z (X z)) :=
  X.integrable s.cont s.low s.high

lemma sort (s : Sorts v F) (z t x y) :
    t * v.gap x y ≤ F (z+t) x + F z y := by
  rw [v.gap_eq]
  linear_combination s.sub z x y - s.slope z t x (x ⊓ y) +
    s.nn (z+t) (x ⊓ y) + s.nn z (x ⊔ y)

private lemma part (s : Sorts v F) {t} (ht : 0 < t) :
    slip v X Y ≤ t * (v ⊤ - v ⊥) + ((∫ z, F z (X z)) + (∫ z, F z (Y z)))/t := by
  refine (slip_later v X Y ht.le).trans (add_le_add_right ((le_div_iff₀' ht).mpr ?_) _)
  rw [slip, ← integral_const_mul, ← integral_add_right_eq_self (fun z => F z (X z)) t,
    ← integral_add ((s.integrable X).comp_add_right _) (s.integrable Y)]
  exact integral_mono ((int_slip ..).const_mul _)
    (((s.integrable X).comp_add_right _).add (s.integrable Y)) (fun _ => s.sort ..)

lemma bound (s : Sorts v F) {t} (ht : 0 < t) :
    error v X Y ≤ 2*t * (v ⊤ - v ⊥) +
      (2/t) * ((∫ z, F z (X z)) + (∫ z, F z (Y z))) := by
  rw [error_eq]
  linear_combination s.part X Y ht + s.part Y X ht

end Sorts

end OAI.NumberTheory.ShaFiniteness.Thermal
