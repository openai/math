module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.Budget

/-!
# Depth tolerances

Depth (S) matches at (S/A) for charge ratio (A). We give
conventions for rounding, and for the margins used under specialization.
Depths are minus log radius in original (not root) variables.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux

variable {J : Type} (S : J → ℝ) (A : ℝ)

abbrev matched : J → ℝ := fun j => S j / A

@[simp] theorem matched_one : matched S 1 = S := funext fun _ => div_one _

/-- Relative depth change at most 1/(2k). -/
def Rounded (S : J → ℝ) (A k : ℝ) (W : J → ℝ) : Prop :=
  ∀ j, |W j - S j / A| ≤ (1 / (2 * k)) * (S j / A)

variable {S A}

theorem Rounded.of_abs {k : ℝ} (hA : 0 < A) (ha : A ≤ k) (hS : ∀ j, 1 ≤ S j)
    {W : J → ℝ} (hw : ∀ j, |W j - S j / A| ≤ 1 / (4 * k^2)) : Rounded S A k W := by
  have hk := hA.trans_le ha
  intro j
  refine (hw j).trans ?_
  calc
    _ ≤ (1 / (2 * k)) * (1 / k) := by field_simp; norm_num
    _ ≤ _ := by gcongr <;> linarith [hS j]

/-- Also covers the manuscript rounding at k ≥ 2. -/
theorem tiny_depth_error {k : ℝ} (hk : 2 ≤ k) :
    Real.exp (-(k^2)) ≤ 1 / (4 * k^2) := by
  have hk4 : 4 ≤ k^2 := by nlinarith
  rw [Real.exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  calc
    _ ≤ Real.exp (k^2-4) * Real.exp 4 := by
      have e4 : (16:ℝ) ≤ Real.exp 4 := by
        simpa using (show (16:ℝ) ≤ Real.exp ((4:ℕ) * (1:ℝ)) from by
          rw [Real.exp_nat_mul]
          exact_mod_cast (show (2:ℝ)^4 ≤ Real.exp 1 ^ 4 by
            gcongr; linarith [Real.add_one_le_exp (1:ℝ)]))
      nlinarith [Real.add_one_le_exp (k^2-4)]
    _ = _ := by rw [← Real.exp_add, sub_add_cancel]

/-- After paying for growth, enough depth remains. -/
structure Margin (S : J → ℝ) (A : ℝ) (W h : J → ℝ) (u : ℝ) : Prop where
  nonneg : 0 ≤ u
  lt : u < 1
  bound : ∀ j, (1-u) * (S j / A) ≤ W j - h j

theorem Margin.safe {W h : J → ℝ} {u : ℝ} (m : Margin S A W h u)
    (hS : ∀ j, 0 < S j) (hA : 0 < A) (j : J) : h j < W j :=
  sub_pos.mp ((mul_pos (sub_pos.mpr m.lt) (div_pos (hS j) hA)).trans_le (m.bound j))

end OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux
