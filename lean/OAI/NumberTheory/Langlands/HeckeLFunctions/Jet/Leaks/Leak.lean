module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Rectangle
import OAI.NumberTheory.Langlands.ED.Width.WidthCone
import Mathlib.Tactic.LinearCombination
import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Narrow

/-!
# Backward propagation of error of a jet probe

Normalized errors k(X), e(X) for a width X. Their control backwards
along a single pair-width step will use two kernel estimates from
an exact pencil. Outputs uniform in arbitrary square scaling n².

An alternative to `det:presentation`: the number of pair-width steps
to get from n²A to n²B for B−A positive semidefinite stays bounded
exactly. No dimension estimates on presentations.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open ED

variable {d : ℕ}

/-- Errors: evaluation kernel and excess (intersection over
evaluation image). -/
structure Leaks (k e : Width (Spread d) → ℝ) : Prop where
  kernel_nonneg {X : Width (Spread d)} : X.Nonneg → 0 ≤ k X
  excess_nonneg {X : Width (Spread d)} : X.Nonneg → 0 ≤ e X
  kernel {X : Width (Spread d)} : X.Nonneg → ∀ x, k X ≤ 2 * k (X + twice x)
  excess {X : Width (Spread d)} : X.Nonneg → ∀ x, e X ≤ 2 * e (X + twice x) + k (X + twice x + twice x)
  split (r : ℚ) : 0 ≤ r → e (r • major d) = 0

namespace Leaks

/-- Kernel error at a split width with twice the score. -/
def test (k : Width (Spread d) → ℝ) (n : ℕ) : ℝ :=
  k (scale n (major d + major d))

theorem test_nonneg {k e} (h : Leaks (d := d) k e) (n : ℕ) : 0 ≤ test k n :=
  h.kernel_nonneg (scale_nonneg _ (major_nonneg.add major_nonneg))

private abbrev Wd (d : ℕ) := Width (Spread d)

private theorem bound_kernel (W : Wd d) (hw : W.Nonneg)
    (hw' : (major d + major d - W).Nonneg) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k e, Leaks k e → ∀ n, k (scale n W) ≤ C * test k n := by
  refine narrow zero_lt_one _ ?_ ?_ W hw hw'
  · exact ⟨1, zero_le_one, fun _ _ _ _ => by rw [one_mul]; exact le_rfl⟩
  · rintro X hx x _ _ ⟨C, hC, ih⟩
    refine ⟨2*C, mul_nonneg (by norm_num) hC, fun k e h n =>
      (h.kernel (scale_nonneg _ hx) ((n : ℚ) • x)).trans ?_⟩
    rw [← scale_twice, ← scale_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih k e h n) (by norm_num)

private theorem bound_excess (c : Dial) (W : Wd d) (hw : W.Nonneg)
    (hw' : (c.margin • major d - W).Nonneg) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k e, Leaks k e → ∀ n, e (scale n W) ≤ C * test k n := by
  have pos := lt_of_lt_of_le zero_lt_one c.one_le_margin
  refine narrow (div_pos (sub_pos.mpr c.margin_lt) pos) _ ?_ ?_ W hw hw'
  · refine ⟨0, le_rfl, fun k e h n => ?_⟩
    rw [scale, smul_smul, h.split _ (by positivity), zero_mul]
  · rintro X hx x hx' hsmall ⟨C, hC, ih⟩
    have hd := twice_nonneg x
    have hk : (major d + major d - (X + twice x + twice x)).Nonneg := by
      rw [smul_smul, div_mul_cancel₀ _ pos.ne', sub_smul, two_smul] at hsmall
      convert hx'.add hsmall using 1
      abel
    obtain ⟨D, hD, ik⟩ := bound_kernel _ ((hx.add hd).add hd) hk
    refine ⟨2*C+D, add_nonneg (mul_nonneg (by norm_num) hC) hD, fun k e h n =>
      (h.excess (scale_nonneg _ hx) ((n : ℚ) • x)).trans ?_⟩
    rw [← scale_twice, ← scale_add, ← scale_add, add_mul, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih k e h n) (by norm_num)) (ik k e h n)

private theorem bound_kernel' (c : Dial) (d : ℕ) (s t : Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k e, Leaks k e → ∀ n,
      k (scale n (sheet c d s t)) ≤ C * test k n := by
  apply bound_kernel _ (sheet_nonneg ..)
  convert (diff_sheet_nonneg c d s t).add
    ((major_nonneg (d := d)).smul (sub_nonneg.mpr c.margin_lt.le)) using 1
  rw [sub_smul, two_smul]
  abel

/-- Error in identifying the four Euler values with intersection ranks.
The estimate is independent even of the scaling parameter in `Leaks`. -/
theorem bound_jump (c : Dial) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k e : Width (Spread d) → ℝ, Leaks k e →
      ∀ (n : ℕ) (I A : Bool → Bool → ℝ),
        (∀ s t, A s t = I s t - e (scale n (sheet c d s t)) + k (scale n (sheet c d s t))) →
        jump A ≤ jump I + C * test k n := by
  obtain ⟨x, x0, hx⟩ := bound_kernel' c d false false
  obtain ⟨y, y0, hy⟩ := bound_kernel' c d true true
  obtain ⟨u, u0, hu⟩ := bound_excess c _ (sheet_nonneg c d false true) (diff_sheet_nonneg ..)
  obtain ⟨v, v0, hv⟩ := bound_excess c _ (sheet_nonneg c d true false) (diff_sheet_nonneg ..)
  refine ⟨x+y+u+v, by positivity, fun k e h n I A eq => ?_⟩
  simp only [jump, eq]
  have ke s t := h.kernel_nonneg (scale_nonneg n (sheet_nonneg c d s t))
  have ex s t := h.excess_nonneg (scale_nonneg n (sheet_nonneg c d s t))
  linear_combination hx k e h n + hy k e h n + hu k e h n + hv k e h n +
    ex false false + ex true true + ke false true + ke true false

end Leaks
end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
