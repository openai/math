module

public import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Metric
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Decay of the truncation error

Quantitative vanishing in `ShiftedLattice.tendsto_clip` when both calls decay
at an exponential scale of the distance.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice

open Real MeasureTheory Set

variable {X : Type*} [Lattice X] [Book X]

/-- An exponential call bound implies a similar quadratic tail bound. -/
lemma decay_tail_sq [Light X] {x y : X} {d s : ℝ} (hd : 0 < d)
    (hxy : ∀ t, 0 ≤ t → call x y t ≤ 2 * d * exp (-t / d))
    (hs : 0 ≤ s) :
    tail x y s ^ 2 ≤ 4 * d^2 * exp (-s / d) := by
  have hi := (integrableOn_Ioi_comp_mul_left_iff (call x y) (s/d) hd).mpr
    (integrable_call_Ioi ..)
  rw [← div_le_div_iff_of_pos_right hd]
  nth_rw 1 [← mul_div_cancel₀ s hd.ne', tail_sq_scaling _ _ _ hd]
  calc
    _ ≤ 2 * ∫ t in Ioi (s/d), 2 * d * exp (-t) := by
      refine mul_le_mul_of_nonneg_left (setIntegral_mono_on hi
        ((integrableOn_exp_neg_Ioi _).const_mul _) measurableSet_Ioi ?_) (by norm_num)
      intro t ht
      have ht' : 0 ≤ t := (div_nonneg hs hd.le).trans (le_of_lt ht)
      simpa [neg_div, hd.ne'] using hxy (d*t) (mul_nonneg hd.le ht')
    _ = _ := by
      rw [integral_const_mul, integral_exp_neg_Ioi, neg_div]
      field_simp
      ring

variable [MetricSpace X] [Priced X]

lemma decay_clip_exp {x y : X}
    (hxy : ∀ {t}, 0 ≤ t → call x y t ≤ 2 * dist x y * exp (-t / dist x y))
    (hyx : ∀ {t}, 0 ≤ t → call y x t ≤ 2 * dist y x * exp (-t / dist y x))
    {s : ℝ} (hs : 0 ≤ s) :
    dist x (clip x y s) ≤ 3 * dist x y * exp ((-s / dist x y) / 2) := by
  rcases eq_or_ne x y with rfl | h
  · simp [(Strip.refl _ hs).clip_eq]
  rw [dist_comm y x] at hyx
  have hd := dist_pos.mpr h
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [dist_clip_sq x y hs]
  refine (add_le_add (decay_tail_sq hd (fun _ => hxy) hs) (decay_tail_sq hd (fun _ => hyx) hs)).trans ?_
  rw [mul_pow, mul_pow, sq (exp _), ← exp_add, add_halves, ← add_mul, ← add_mul]
  gcongr
  norm_num

lemma decay_clip {x y : X}
    (hxy : ∀ {t}, 0 ≤ t → call x y t ≤ 2 * dist x y * exp (-t / dist x y))
    (hyx : ∀ {t}, 0 ≤ t → call y x t ≤ 2 * dist y x * exp (-t / dist y x))
    (s : ℝ) :
    s * dist x (clip x y s) ≤ 100 * dist x y ^ 2 := by
  rcases le_total s 0 with hs | hs
  · exact (mul_nonpos_of_nonpos_of_nonneg hs dist_nonneg).trans (by positivity)
  rcases eq_or_ne x y with rfl | h
  · simp [(Strip.refl _ hs).clip_eq]
  have hd := dist_pos.mpr h
  calc
    _ ≤ s * (3 * dist x y * exp ((-s / dist x y) / 2)) :=
      mul_le_mul_of_nonneg_left (decay_clip_exp hxy hyx hs) hs
    _ = 6 * dist x y ^ 2 * ((s / dist x y / 2) / exp (s / dist x y / 2)) := by
      rw [neg_div, neg_div, exp_neg]
      field_simp
      ring
    _ ≤ _ := by
      apply mul_le_of_le_one_right (by positivity)
        ((div_le_one (exp_pos _)).mpr ((lt_add_one _).le.trans (add_one_le_exp _))) |>.trans
      gcongr
      norm_num

end OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice
