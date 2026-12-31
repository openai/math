module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Taylor estimates in the shifted variable
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift

open Real Set
open scoped ContDiff

set_option autoImplicit false

local notation "I" => Icc (1:ℝ) (exp 1)
local notation "ℓ" => fun x => -log x

variable {k : ℕ} {C : ℝ} {φ : ℝ → ℝ}

/-- Taylor coefficient to be placed at an edge at height z. -/
def chipAt (φ : ℝ → ℝ) (z d : ℝ) (j : ℕ) :=
  (j.factorial : ℝ)⁻¹ * iteratedDerivWithin j (fun x => φ (z - log x)) I 1 * d^j

theorem chipAt_zero (φ : ℝ → ℝ) (z d : ℝ) : chipAt φ z d 0 = φ z := by
  simp [chipAt]

structure ChipBounds (φ : ℝ → ℝ) (C : ℝ) (k : ℕ) : Prop where
  diff : ContDiff ℝ ∞ φ
  bound : ∀ i, i ≤ k → ∀ x, ‖iteratedDeriv i φ x‖ ≤ C

namespace ChipBounds

theorem val (h : ChipBounds φ C k) (x) : |φ x| ≤ C := by
  simpa using h.bound 0 (Nat.zero_le _) x

theorem nonneg (h : ChipBounds φ C k) : 0 ≤ C :=
  (abs_nonneg _).trans (h.val 0)

theorem lip (h : ChipBounds φ C k) (hk : 1 ≤ k) (x y) :
    |φ y - φ x| ≤ C * |y - x| := by
  apply (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => h.diff.differentiable (by simp) z) _ (mem_univ x) (mem_univ y)
  exact fun z _ => by simpa using h.bound 1 hk z

private theorem one_lt : 1 < exp 1 := one_lt_exp_iff.mpr one_pos

private theorem smooth : ContDiffOn ℝ ∞ ℓ I :=
  contDiffOn_log.neg.mono (fun _ hx => (zero_lt_one.trans_le hx.1).ne')

private theorem inner (k : ℕ) : ∃ D : ℝ, 0 ≤ D ∧
    ∀ x ∈ I, ∀ i : ℕ, 1 ≤ i → i ≤ k →
      ‖iteratedFDerivWithin ℝ i ℓ I x‖ ≤ D ^ i := by
  choose d hd using fun i : ℕ => isCompact_Icc.exists_bound_of_continuousOn
    (smooth.continuousOn_iteratedFDerivWithin (m := i) (WithTop.coe_le_coe.mpr le_top) (uniqueDiffOn_Icc one_lt))
  obtain ⟨D, hD⟩ := ((finite_Iic k).image d).bddAbove
  refine ⟨max 1 D, by positivity, fun x hx i hi hik => (hd i x hx).trans ?_⟩
  calc
    d i ≤ D := hD ⟨i, hik, rfl⟩
    _ ≤ max 1 D := le_max_right _ _
    _ ≤ _ := le_self_pow₀ (le_max_left _ _) (by omega)

private theorem dr (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {φ : ℝ → ℝ} {C}, ChipBounds φ C k → ∀ z : ℝ,
      ContDiffOn ℝ ∞ (fun x => φ (z - log x)) I ∧
      ∀ x ∈ I, ‖iteratedDerivWithin k (fun x => φ (z - log x)) I x‖ ≤ B*C := by
  obtain ⟨D, dp, hd⟩ := inner k
  refine ⟨k.factorial * D ^ k, by positivity, ?_⟩
  intro φ C h z
  have sm : ContDiffOn ℝ ∞ (fun x => φ (z + x)) univ :=
    (h.diff.comp (contDiff_const.add contDiff_id)).contDiffOn
  simp only [sub_eq_add_neg]
  refine ⟨sm.comp smooth (mapsTo_univ ..), fun x hx => ?_⟩
  rw [← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, mul_right_comm]
  apply norm_iteratedFDerivWithin_comp_le sm smooth (WithTop.coe_le_coe.mpr le_top) uniqueDiffOn_univ
    (uniqueDiffOn_Icc one_lt) (mapsTo_univ ..) hx _ (hd x hx)
  intro i hi
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, iteratedDerivWithin_univ,
    iteratedDeriv_comp_const_add]
  exact h.bound i hi _

theorem estimate (k : ℕ) (hk : 1 ≤ k) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {φ : ℝ → ℝ} {C}, ChipBounds φ C k →
      ∀ {z s d w : ℝ}, d * w = exp s - 1 → s ∈ Icc (0:ℝ) 1 →
        |φ (z - s) - ∑ j : Fin k, chipAt φ z d j * w^j.val| ≤ A * C * s^k := by
  obtain _ | k := k
  · omega
  obtain ⟨B, B0, hB⟩ := dr (k+1)
  refine ⟨B * 2^(k+1) / k.factorial, by positivity, ?_⟩
  intro φ C h z s d w eq hs
  have hx : exp s ∈ I := ⟨one_le_exp hs.1, exp_le_exp.mpr hs.2⟩
  have he : exp s - 1 ≤ 2 * s := by
    simpa only [abs_of_nonneg hs.1] using (le_abs_self _).trans
      (Real.abs_exp_sub_one_le (show |s| ≤ 1 by rw [abs_of_nonneg hs.1]; exact hs.2))
  obtain ⟨sm, bd⟩ := hB h z
  have low : ((k:ℕ∞ω) + 1) ≤ ∞ := by
    rw [← Nat.cast_add_one]
    exact WithTop.coe_le_coe.mpr le_top
  have t := taylor_mean_remainder_bound one_lt.le (sm.of_le low) hx bd
  have eqn : taylorWithinEval (fun x => φ (z - log x)) k I 1 (exp s)
      = ∑ j : Fin (k+1), chipAt φ z d j * w^j.val := by
    rw [taylor_within_apply, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← eq, mul_pow, chipAt, smul_eq_mul]
    ring
  rw [eqn, log_exp, Real.norm_eq_abs] at t
  refine t.trans ?_
  calc
    _ ≤ B*C*(2*s)^(k+1) / k.factorial :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hx.1) he _)
          (mul_nonneg B0 h.nonneg)) (by positivity)
    _ = _ := by rw [mul_pow]; ring

end ChipBounds

end OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift
