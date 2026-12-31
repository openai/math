module

public import OAI.NumberTheory.Langlands.Normal.Gaussian
public import OAI.NumberTheory.Langlands.LatticeModifications.SpeedBasic

/-!
# Uniform Mills estimate

Exact score threshold used on straightened leaves.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Real ProbabilityTheory Filter MeasureTheory

namespace Normal

/-- Density at a perturbed peak, measured against the ideal score exponential. -/
theorem density_move {p : ℝ} (hp : 0 < p) (s : ℝ) :
    density ((p ^ 2 + s) / p) = density p * exp (-s) * exp (-(s ^ 2 / 2) / p ^ 2) := by
  unfold density
  rw [mul_assoc, mul_assoc, ← exp_add, ← exp_add]
  congr 2
  field_simp
  ring

private theorem exp_error (p s : ℝ) :
    |exp (-(s ^ 2 / 2) / p ^ 2) - 1| ≤ s ^ 2 / 2 / p ^ 2 := by
  rw [neg_div]
  set a := s ^ 2 / 2 / p ^ 2
  have ha : 0 ≤ a := by unfold a; positivity
  rw [abs_of_nonpos (sub_nonpos.mpr <| exp_le_one_iff.mpr <| neg_nonpos.mpr ha)]
  linarith [add_one_le_exp (-a)]


theorem tail_move {p s : ℝ} (hp : 0 < p) (hs : -(p ^ 2 / 2) ≤ s) :
    |tail ((p ^ 2 + s) / p) - leading p * exp (-s)| ≤
      (s ^ 2 / 2 + |s| * 2 + 4) / p ^ 2 * (leading p * exp (-s)) := by
  set x := (p ^ 2 + s) / p
  have hpx : p / 2 ≤ x := (le_div_iff₀ hp).mpr (by linarith)
  have hx : 0 < x := (half_pos hp).trans_le hpx
  set D := leading p * exp (-s)
  have hD : 0 < D := mul_pos (leading_pos hp) (exp_pos _)
  let E := exp (-(s ^ 2 / 2) / p ^ 2)
  have hE : E ≤ 1 := exp_le_one_iff.mpr (by rw [neg_div]; simp; positivity)
  have hd : density x = D * p * E := by
    rw [density_move hp s]
    dsimp [E, D, leading]
    field_simp
  have ht : tail x ≤ D * 2 := by
    refine (tail_le_leading hx).trans ((div_le_iff₀ hx).mpr ?_)
    rw [hd, mul_assoc D, mul_assoc D]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_right hp.le hE).trans (by linarith : p ≤ 2 * x)) hD.le
  have eq : tail x - D =
      D * (E - 1) - (s / p ^ 2) * tail x - call x / p := by
    rw [call, hd]
    dsimp [x]
    field_simp
    ring
  rw [eq]
  refine (abs_sub ..).trans <| (add_le_add_left (abs_sub ..) _).trans ?_

  rw [abs_mul, abs_of_pos hD, abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hp),
    abs_of_pos (tail_pos _), abs_of_pos (div_pos (call_pos _) hp)]
  have hc : call x ≤ D * 2 / (p / 2) :=
    (call_le_tail hx).trans (div_le_div₀ (by positivity) ht (half_pos hp) hpx)
  calc
    _ ≤ D * (s ^ 2 / 2 / p ^ 2) + (|s| / p ^ 2) * (D * 2) + D * 2 / (p / 2) / p := by
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (exp_error p s) hD.le)
        (mul_le_mul_of_nonneg_left ht (by positivity))) (div_le_div_of_nonneg_right hc hp.le)
    _ = _ := by ring

end Normal

namespace LatticeModifications.Micro

variable (m : Micro)

/-- Mass at score s on one exact leaf. -/
def leafTail (s : ℝ) :=
  (gaussianReal 0 (m.peak ^ 2).toNNReal).real (Set.Ici (m.peak ^ 2 + s))

theorem leafTail_eq_normal (s : ℝ) :
    m.leafTail s = Normal.tail ((m.peak ^ 2 + s) / m.peak) :=
  Normal.gaussian_sq_Ici m.peak_pos _

theorem leafTail_pos (s : ℝ) : 0 < m.leafTail s := by
  rw [leafTail_eq_normal]
  exact Normal.tail_pos _

positivity_by Micro.leafTail _ _ using leafTail_pos

theorem tail_eq_leading : m.tail = Normal.leading m.peak := by
  unfold tail Normal.leading Normal.density
  ring

theorem leafTail_bound {s : ℝ} (hs : -(m.peak ^ 2 / 2) ≤ s) :
    |m.leafTail s - m.tail * exp (-s)| ≤
      (s ^ 2 / 2 + |s| * 2 + 4) / m.peak ^ 2 * (m.tail * exp (-s)) := by
  rw [leafTail_eq_normal, tail_eq_leading]
  exact Normal.tail_move m.peak_pos hs

theorem mills (c : ℝ) :
    ∀ᶠ m in comap Micro.M atTop, ∀ s : ℝ, |s| ≤ c →
      |m.leafTail s - m.tail * exp (-s)| ≤ m.peak⁻¹ * (m.tail * exp (-s)) := by
  have hm : Tendsto Micro.peak (comap Micro.M atTop) atTop := by
    apply tendsto_atTop_mono _ tendsto_comap
    intro m
    exact le_mul_of_one_le_right m.M_pos.le (one_le_pow₀ m.lg_gt.le)
  filter_upwards [hm.eventually (eventually_ge_atTop (c ^ 2 / 2 + c * 2 + 4))]
    with m hm s hs

  have hs' : -(m.peak ^ 2 / 2) ≤ s := by
    nlinarith [neg_le_abs s, sq_nonneg (m.peak - 1)]
  refine (m.leafTail_bound hs').trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [div_le_iff₀ (by positivity), sq m.peak, inv_mul_cancel_left₀ m.peak_pos.ne']
  exact (add_le_add_left (add_le_add (div_le_div_of_nonneg_right
    (sq_le_sq.mpr (hs.trans (le_abs_self c))) (by norm_num))
      (mul_le_mul_of_nonneg_right hs (by norm_num))) _).trans hm

end LatticeModifications.Micro
end OAI.NumberTheory.Langlands
