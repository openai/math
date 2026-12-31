module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Chandelier

/-!
# The flicker test via rank
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass


open Depths
open scoped Ac
set_option autoImplicit false

universe u
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C]

variable {X : C} {x y : Sb X} {w u h ε : ℝ}

lemma flicker_eq (hp : 0 ≤ h) (x : Sb X) {s} (hs : 0 ≤ s) :
    flicker x h s = (rk (dunk s x) - rk (dunk (s+h) x))/h := by
  rw [flicker, crop_rk, dunk_add hp hs]

lemma flicker_test (hp : 0 < h)
    (e : ∀ s : ℝ, 0 ≤ s → |rk (dunk s x)/u - rk (dunk s y)/w| ≤ ε/2 * h)
    {s} (hs : 0 ≤ s) : |flicker x h s / u - flicker y h s / w| ≤ ε := by
  rw [flicker_eq hp.le _ hs, flicker_eq hp.le _ hs,
    div_right_comm _ h, div_right_comm _ h w,
    ← sub_div, abs_div, abs_of_pos hp, div_le_iff₀ hp, sub_div _ _ u,
    sub_div _ _ w, sub_sub_sub_comm]
  refine (abs_sub ..).trans ((add_le_add (e _ hs) (e _ (add_nonneg hs hp.le))).trans ?_)
  exact le_of_eq (by ring)

lemma flicker_bound (hp : 0 < h) (load : ℝ)
    (e : ∀ s : ℝ, 0 ≤ s → |rk (dunk s x)/u - max (load-s) 0| ≤ ε/2 * h) :
    flicker x h 0 /u ≤ 1 + ε := by
  rw [flicker_eq hp.le _ le_rfl, div_right_comm, div_le_iff₀ hp, sub_div, zero_add]
  have le : max (load-0) 0 ≤ max (load-h) 0 + h :=
    max_le (by rw [sub_zero, ← sub_le_iff_le_add]; exact le_max_left ..)
      (add_nonneg (le_max_right ..) hp.le)
  linarith [(abs_le.mp (e 0 le_rfl)).2, (abs_le.mp (e h hp.le)).1]

lemma dunk_error {load z : ℝ} (up : 0 < u)
    (tz : ∀ s : ℝ, 0 ≤ s → rk (dunk s y) = max (load-s) 0 * z)
    (a : y ≤ x)
    (b : gap x y ≤ ε/2*h*u)
    (near : max load 0 * |z-u| ≤ ε/2*h*u)
    (s : ℝ) (hs : 0 ≤ s) :
    |rk (dunk s x)/u - max (load-s) 0| ≤ ε*h := by
  rw [div_sub' up.ne', mul_comm u, abs_div, abs_of_pos up, div_le_iff₀ up]
  have d := (dunk_gap s x y).trans b
  have m := dunk_mono s a
  rw [gap, inf_eq_right.mpr m] at d
  have d' : |rk (dunk s x) - rk (dunk s y)| ≤ ε/2*h*u := by
    rwa [abs_of_nonneg (sub_nonneg.mpr (Ranked.rk_strictMono.monotone m))]
  have e : |rk (dunk s y) - max (load-s) 0 * u| ≤ ε/2*h*u := by
    rw [tz s hs, ← mul_sub, abs_mul, abs_of_nonneg (le_max_right ..)]
    exact le_trans (mul_le_mul_of_nonneg_right
      (max_le_max (sub_le_self _ hs) le_rfl) (abs_nonneg _)) near
  exact (abs_sub_le _ _ _).trans ((add_le_add d' e).trans (le_of_eq (by ring)))

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
