module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.SignSupport

/-!
# Aggregating signed sample errors
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace

/-- A signed objective estimate with sampled tick and left/right/total masses. -/
@[expose] def Blend (δ r a t l g m : ℝ) : Prop :=
  |a/r - (t - l/2 - g/2 + m/4)| ≤ δ^4 * m

variable {δ r : ℝ} {ι : Type*}

theorem Blend.scale {a t l g m : ℝ} (h : Blend δ r a t l g m) {w : ℝ} (hw : 0 ≤ w) :
    Blend δ r (w*a) (w*t) (w*l) (w*g) (w*m) := by
  have e := mul_le_mul_of_nonneg_left h hw
  rwa [← abs_of_nonneg hw, ← abs_mul, abs_of_nonneg hw, mul_left_comm _ (δ^4),
    mul_sub, ← mul_div_assoc, mul_add, mul_sub, mul_sub,
    ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc] at e

variable {a t l g m : ι → ℝ}

theorem blend_sum [Fintype ι] (h : ∀ i, Blend δ r (a i) (t i) (l i) (g i) (m i)) :
    Blend δ r (∑ i, a i) (∑ i, t i) (∑ i, l i) (∑ i, g i) (∑ i, m i) := by
  unfold Blend
  simp only [Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h i)

theorem blend_expect (p : FinLaw ι) (h : ∀ i, Blend δ r (a i) (t i) (l i) (g i) (m i)) :
    Blend δ r (p.expect a) (p.expect t) (p.expect l) (p.expect g) (p.expect m) := by
  unfold Blend
  simp only [div_eq_mul_inv, ← p.expect_mul_const, ← p.expect_const_mul,
    ← p.expect_sub, ← p.expect_add]
  exact expect_abs p fun i => by simpa only [Blend, div_eq_mul_inv] using h i

theorem Blend.finish {a t l g m L G : ℝ} (h : Blend δ r a t l g m)
    (hd : δ^4 ≤ 1)
    (hl : |l - L| ≤ δ^4) (hg : |g - G| ≤ δ^4) (hm : |m - 1| ≤ δ^4) :
    |a/r - (t - L/2 - G/2 + 1/4)| ≤ 10*δ^4 := by
  unfold Blend at h
  rw [abs_le] at *
  have hu : m ≤ 2 := by linarith
  have hv := mul_le_mul_of_nonneg_left hu (show 0 ≤ δ^4 by positivity)
  constructor <;> linarith

end OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace
