module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Scale

/-! Elementary geometry estimates at large scale. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open Analysis.Langlands ArithmeticIntersections

open Real

variable (a : Arc)

theorem upper_eq : a.upper = exp a.len * a.lower := by
  unfold FBand.upper FBand.lower FBand.len
  rw [← exp_add]; congr 1; ring

theorem lower_eq : a.lower = exp (-a.len) * a.upper := by
  unfold FBand.upper FBand.lower FBand.len
  rw [← exp_add]; congr 1; ring

theorem moment_eq : a.moment = (exp a.len - 1) * a.lower := by
  unfold FBand.moment
  rw [upper_eq]; ring

theorem lower_len : a.lower * a.len ≤ a.moment := by
  rw [moment_eq, mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp a.len]) a.lower_pos.le

theorem upper_len : a.moment ≤ a.upper * a.len := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-a.len)) a.upper_pos.le
  rw [← lower_eq] at h
  unfold FBand.moment
  linarith

theorem exp_len : exp a.len ≤ 1 + 2*a.len := by
  have h : a.len ≤ 0.02 := a.short
  calc exp a.len
    _ ≤ 1 / (1 - a.len) := exp_bound_div_one_sub_of_interval a.len_pos.le (by linarith)
    _ ≤ _ := by rw [div_le_iff₀ (by linarith)]; nlinarith [a.len_pos]

theorem upper_le : a.upper ≤ 2 * a.lower := by
  have h : a.len ≤ 0.02 := a.short
  rw [upper_eq]
  exact mul_le_mul_of_nonneg_right (by linarith [exp_len a]) a.lower_pos.le

theorem shift_lower (x) : (a.shift x).lower = a.lower * exp x := exp_add ..

namespace Scale

variable {s : Scale} {a : Arc}

theorem Mini.shift (h : s.Mini a) (x) : s.Mini (a.shift x) := by
  simpa only [Mini, FBand.shift_len] using h

theorem Mini.upper_le (h : s.Mini a) : a.upper ≤ (1 + 4*s.d) * a.lower := by
  rw [upper_eq]
  exact mul_le_mul_of_nonneg_right (by linarith [h.2, exp_len a]) a.lower_pos.le

def Large (s : Scale) : Prop := 10^6 ≤ s.M

namespace Large
variable (h : s.Large)
include h

lemma million : 10^6 ≤ s.M := h

lemma one : 1 ≤ s.M := le_trans (by norm_num) h.million

lemma one_nat : 1 ≤ s.m := by
  have h' := h.one
  unfold M at h'
  exact_mod_cast h'

lemma pos : 0 < s.M := lt_of_lt_of_le zero_lt_one h.one

lemma M_le_exp : s.M ≤ exp (s.M / 100) := by
  apply le_trans _ (quadratic_le_exp_of_nonneg (by linarith [h.one]))
  nlinarith [h.million]

lemma pow_exp (k : ℕ) : s.M^k ≤ exp (k * (s.M / 100)) := by
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ h.pos.le h.M_le_exp k

lemma d_small : s.d ≤ 1 / 10^6 := by
  rw [d, neg_div, exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (h.million.trans h.M_le_exp)

lemma d_le : s.d ≤ 1 := h.d_small.trans (by norm_num)

lemma pow_mono {k j : ℕ} (hkj : k ≤ j) : s.M^k ≤ s.M^j :=
  pow_le_pow_right₀ h.one hkj

lemma grows (k j : ℕ) (hkj : k < j := by decide) : 10^6 * s.M^k ≤ s.M^j := calc
  _ ≤ s.M * s.M^k := mul_le_mul_of_nonneg_right h.million (pow_nonneg h.pos.le _)
  _ ≤ _ := by rw [← pow_succ']; exact h.pow_mono hkj

lemma big (j : ℕ) (hj : 0 < j := by decide) : 10^6 ≤ s.M^j := by
  simpa using h.grows 0 j hj

end Large

variable {b : Box}

lemma Mid.t_pos (hx : s.Mid b) : 1 / s.M^2 ≤ b.band.upper * b.age :=
  hx.lower.trans (mul_le_mul_of_nonneg_right b.band.lower_lt_upper.le b.pos.le)

lemma Mid.t_cap (hx : s.Mid b) : b.band.lower * b.age ≤ s.M^2 :=
  le_trans (mul_le_mul_of_nonneg_right b.band.lower_lt_upper.le b.pos.le) hx.upper

lemma Mid.age (hx : s.Mid b) (h : s.Large) : exp (s.M ^ 65 / 4) ≤ b.age := by
  rw [← mul_le_mul_iff_right₀ b.band.lower_pos]
  apply le_trans _ hx.lower
  rw [le_div_iff₀ (pow_pos h.pos _)]
  apply le_trans (mul_le_mul_of_nonneg_left (h.pow_exp 2)
    (mul_nonneg b.band.lower_pos.le (exp_pos _).le))
  unfold FBand.lower
  rw [← exp_add, ← exp_add, exp_le_one_iff]
  push_cast
  linarith [b.band.lt, hx.right, h.one, h.grows 1 65]


lemma Mid.mass_one (hx : s.Mid b) (h : s.Large) (hlen : s.d ≤ b.band.len) :
    1 ≤ b.mass := by
  apply le_trans _ (mul_le_mul (hx.age h) hlen s.d_pos.le b.pos.le)
  rw [d, ← exp_add, one_le_exp_iff]
  linarith [h.one, h.grows 1 65]

lemma Mid.age_one (hx : s.Mid b) (h : s.Large) : 1 ≤ b.age :=
  le_trans (one_le_exp (div_nonneg (pow_nonneg h.pos.le _) (by norm_num))) (hx.age h)

lemma c_exp (s : Scale) : s.c = exp (-s.M / 10) := by
  rw [c, d, ← exp_nat_mul]
  congr 1; push_cast; ring

end Scale

open Filter

lemma Frame.large {I : Type} {U : UFrame I} (s : Frame U) :
    ∀ᶠ i in U.f, (s i).Large := by
  have h := (huge_iff.mp s.huge (10^6)).le
  push_cast at h
  ultra at h
  unfold Scale.Large
  norm_num; exact h

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
