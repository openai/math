module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Template

/-!
# Chain parameter inequalities
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open MeasureTheory Analysis.Langlands.Square Set

variable {X c : ℝ} {m j : ℕ}

lemma weight_mono (hj : j ≤ m) : weight X j ≤ weight X m :=
  add_le_add_left (Nat.cast_le.mpr hj) _

lemma ratio_le_weight (j : ℕ) : ratio X ≤ weight X j :=
  weight_zero.symm.trans_le (weight_mono (Nat.zero_le j))

lemma weight_succ (X : ℝ) (j : ℕ) : weight X (j+1) = weight X j + 1 := by
  rw [weight, weight, Nat.cast_add, Nat.cast_one, add_right_comm]

lemma gap_eq : gap X = ratio X * ratio X := pow_add _ 1200 1200

/-- Default largeness assumption for chain and pulse parameters. -/
def Large (X : ℝ) : Prop := 1000 ≤ X

lemma Template.Good.big {t : Template X} (ht : t.Good) : Large X := ht.large

namespace Large

open Template

variable (h : Large X)
include h

lemma lower : 1000 ≤ X := h
lemma one : 1 ≤ X := le_trans (by norm_num) h.lower
lemma pos : 0 < X := zero_lt_one.trans_le h.one
lemma inv_pos : 0 < X⁻¹ := inv_pos_of_pos h.pos
lemma inv_le : X⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h.one

lemma ip_pos (j : ℕ) : 0 < X⁻¹ ^ j := pow_pos h.inv_pos _
lemma ip_le (e : j ≤ m) : X⁻¹ ^ m ≤ X⁻¹ ^ j :=
  pow_le_pow_of_le_one h.inv_pos.le h.inv_le e

lemma ip_one (j : ℕ) : X⁻¹ ^ j ≤ 1 := pow_le_one₀ h.inv_pos.le h.inv_le

/-- Absorb a positive power into a negative power. -/
lemma pow_mul_ip_le (n : ℕ) (e : n + j ≤ m) : X ^ n * X⁻¹ ^ m ≤ X⁻¹ ^ j := by
  rw [← le_inv_mul_iff₀ (pow_pos h.pos n), ← inv_pow, ← pow_add]
  exact h.ip_le e

lemma mul_ip_le' (hc : c ≤ X) (e : j < m) : c * X⁻¹ ^ m ≤ X⁻¹ ^ j := by
  refine (mul_le_mul_of_nonneg_right hc (h.ip_pos _).le).trans ?_
  simpa only [pow_one] using h.pow_mul_ip_le (j := j) (m := m) 1 (by omega)

/-- Absorb a small constant into a negative power. -/
lemma mul_ip_le (hc : c ≤ 1000) (e : j < m) : c * X⁻¹ ^ m ≤ X⁻¹ ^ j :=
  h.mul_ip_le' (hc.trans h.lower) e

lemma mul_ip_one (hc : c ≤ 1000) (e : 0 < m) : c * X⁻¹ ^ m ≤ 1 :=
  (h.mul_ip_le hc e).trans_eq (pow_zero _)

lemma weight_le (hm : (m : ℝ) ≤ X) : weight X m ≤ 2 * X := by
  rw [two_mul]
  exact add_le_add hm ((h.ip_one 1200).trans h.one)

lemma ratio_pos : 0 < ratio X := h.ip_pos _
lemma gap_pos : 0 < gap X := h.ip_pos _
lemma rad_pos : 0 < rad X := h.ip_pos _
lemma drift_pos : 0 < drift X := h.ip_pos _
lemma drift_one : drift X ≤ 1 := h.ip_one _
lemma weight_pos (j : ℕ) : 0 < weight X j := Chain.weight_pos h.pos j
lemma weight_lower (hm : 1 ≤ m) : 1 ≤ weight X m :=
  (by exact_mod_cast hm : (1:ℝ) ≤ m).trans (le_add_of_nonneg_right h.ratio_pos.le)

lemma breadth_lower (m j : ℕ) : rad X ≤ breadth X m j := by
  unfold breadth; split
  · exact le_rfl
  · exact le_mul_of_one_le_left h.rad_pos.le (by norm_num)

lemma breadth_upper (m j : ℕ) : breadth X m j ≤ 2 * rad X := by
  unfold breadth; split
  · exact le_mul_of_one_le_left h.rad_pos.le (by norm_num)
  · exact le_rfl

end Large
end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
