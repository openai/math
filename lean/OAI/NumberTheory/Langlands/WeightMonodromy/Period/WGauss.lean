module

public import Mathlib.RingTheory.WittVector.Domain
public import OAI.NumberTheory.Langlands.TiltOfCp
public import OAI.NumberTheory.Langlands.Ainf.GaussBasic
import OAI.NumberTheory.Langlands.BallField

/-!
# Some more Ainf Gauss norm lemmas

For the period and Hermite arguments.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

namespace WGauss

open ArithmeticGeometry.Langlands Langlands

open Langlands.Ainf

variable {p : ℕ} [Fact p.Prime]
variable {s d e : ℝ} {x y : AinfC p}

abbrev Ball (p : ℕ) [Fact p.Prime] := unitBall (Tilt p (Cp p))

/-- Reduction mod p. -/
def red : AinfC p →+* Ball p := WittVector.constantCoeff

/-- Teichmuller. -/
abbrev teich (p : ℕ) [Fact p.Prime] : Ball p →* AinfC p := WittVector.teichmuller p

lemma red_teich (x : Ball p) : red (teich p x) = x := rfl

lemma dvd_ball {a b : Ball p} (h : ‖b‖ ≤ ‖a‖) : a ∣ b := by
  by_cases ha : a.val = 0
  · have : ‖b‖ ≤ 0 := h.trans (by change ‖a.val‖ ≤ 0; rw [ha, norm_zero])
    rw [norm_le_zero_iff] at this
    rw [this]
    exact dvd_zero _
  refine ⟨⟨b.val / a.val, ?_⟩, Subtype.ext (mul_div_cancel₀ _ ha).symm⟩
  rw [mem_unitBall, norm_div, div_le_one (norm_pos_iff.mpr ha)]
  exact h

section
variable (hs : 0 < s)
include hs

lemma low_one : Low s (1 : AinfC p) 0 := by simp [Low, gauss_one hs]

lemma low_pow (hx : Low s x d) (n : ℕ) : Low s (x ^ n) (n * d) := by
  induction n with
  | zero => simpa using low_one hs
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hx hs

lemma low_prod {ι : Type*} {t : Finset ι} {f : ι → AinfC p} {w : ι → ℝ}
    (h : ∀ i ∈ t, Low s (f i) (w i)) :
    Low s (∏ i ∈ t, f i) (∑ i ∈ t, w i) := by
  classical
  induction t using Finset.induction with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact low_one hs
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) hs

lemma high_prod {ι : Type*} {t : Finset ι} {f : ι → AinfC p} {w : ι → ℝ}
    (h : ∀ i ∈ t, High s (f i) (w i)) :
    High s (∏ i ∈ t, f i) (∑ i ∈ t, w i) := by
  classical
  induction t using Finset.induction with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact high_base hs _
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) hs

lemma high_dvd (hx : High s x d) (hd : x ∣ y) : High s y d := by
  obtain ⟨z, rfl⟩ := hd
  simpa using hx.mul (high_base hs z) hs

lemma low_of_high_diff (hx : Low s x d) (hy : High s (y - x) e)
    (hlt : d < e) : Low s y d := by
  have hadd := gauss_add hs y (-(y - x))
  rw [gauss_neg hs, show y + -(y - x) = x by ring] at hadd
  exact (le_max_iff.mp (hx.le_gauss.trans hadd)).resolve_right
    (not_le.mpr (hy.gauss_le.trans_lt (pRad_strictAnti p hlt)))

lemma low_red (hx : Shallow p (red x) d) : Low s x (s * d) := by
  refine (low_iff_digit hs).mpr ⟨0, ?_⟩
  rw [WittVector.digit_zero_eq, Nat.cast_zero, sub_zero, mul_div_cancel_left₀ _ hs.ne']
  exact hx

lemma high_red (hx : Deep p (red x) d) (hd : s * d ≤ 1) :
    High s x (s * d) := by
  rw [high_iff_digit hs]
  rintro (_|n)
  · rw [WittVector.digit_zero_eq, Nat.cast_zero, sub_zero, mul_div_cancel_left₀ _ hs.ne']
    exact hx
  · apply (deep_zero_iff.mpr (x.digit _).2).mono
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hd.trans (by exact_mod_cast n.succ_pos))) hs.le

lemma high_p_pow (n : ℕ) : High s ((p : AinfC p) ^ n) n := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact high_base hs _
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    exact ih.mul (gauss_p hs).le hs

lemma low_nat {n : ℕ} (hn : 0 < n) : Low s (n : AinfC p) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : p ∣ n
    · obtain ⟨k, rfl⟩ := h
      have hk := Nat.pos_of_mul_pos_left hn
      have ht : k < p * k :=
        lt_mul_of_one_lt_left hk (Fact.out : p.Prime).one_lt
      rw [Nat.cast_mul]
      refine ((show Low s (p : AinfC p) 1 from (gauss_p hs).ge).mul (ih k ht hk) hs).mono ?_
      rw [add_comm]
      exact_mod_cast ht
    · have hr : Shallow p (red (n : AinfC p)) 0 := by
        rw [map_natCast, shallow_zero_iff, ← not_lt, ← unitBall.residue_eq_zero, map_natCast,
          CharP.cast_eq_zero_iff _ p]
        exact h
      exact (low_red hs hr).mono (by simp)

lemma nil_rect (hx : High s x d) {n : ℕ} (hn : 0 < n) (he : s * e + n ≤ d) :
    ∃ z : Ball p, Deep p z e ∧ ∃ a b, x = teich p z * a + p ^ n * b := by
  obtain ⟨i, hi, hm⟩ := Finset.exists_max_image (Finset.range n) (fun j => ‖x.digit j‖)
    (Finset.nonempty_range_iff.mpr hn.ne')
  refine ⟨x.digit i, ?_, ?_⟩
  · refine ((high_iff_digit hs).mp hx i).mono ?_
    rw [le_div_iff₀' hs, le_sub_iff_add_le]
    exact (add_le_add le_rfl (Nat.cast_le.mpr (Finset.mem_range.mp hi).le)).trans he
  · obtain ⟨b, hb⟩ := WittVector.dvd_sub_sum x n
    obtain ⟨a, ha⟩ : teich p (x.digit i) ∣
        ∑ j ∈ Finset.range n, WittVector.teichmuller p (x.digit j) * p ^ j :=
      Finset.dvd_sum fun j hj => dvd_mul_of_dvd_left (map_dvd _ (dvd_ball (hm j hj))) _
    exact ⟨a, b, by rw [← ha, ← hb, add_sub_cancel]⟩

end

lemma dvd_iff : (p : AinfC p) ∣ x ↔ red x = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
  · intro h
    change x.coeff 0 = 0 at h
    simpa [WittVector.digit_zero_eq, h] using WittVector.dvd_sub_sum x 1

lemma prime_p : Prime (p : AinfC p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro he
    have h := gauss_p (p := p) (A := Cp p) zero_lt_one
    rw [he, gauss_zero zero_lt_one] at h
    exact (pRad_pos p 1).ne h
  · intro hu
    have h : (p : AinfC p) ∣ 1 := hu.dvd
    rw [dvd_iff, map_one] at h
    exact one_ne_zero h
  · intro x y
    rw [dvd_iff, dvd_iff, dvd_iff, map_mul]
    exact mul_eq_zero.mp

variable (p)

abbrev cut (n : ℕ) := Ideal.Quotient.mk (Ideal.span {(p : AinfC p) ^ n})

variable {p}

lemma cut_zero (n : ℕ) : cut p n x = 0 ↔ (p : AinfC p) ^ n ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

lemma cut_regular (hx : red x ≠ 0) (n : ℕ) : IsLeftRegular (cut p n x) := by
  intro a b hab
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← sub_eq_zero, ← map_sub, cut_zero]
  apply prime_p.pow_dvd_of_dvd_mul_left n (dvd_iff.not.mpr hx)
  rwa [← cut_zero, map_mul, map_sub, mul_sub, sub_eq_zero]

lemma cut_low {n : ℕ} (hs : 0 < s) (hx : Low s x d) (hlt : d < n)
    (he : cut p n y = cut p n x) :
    Low s y d :=
  low_of_high_diff hs hx (high_dvd hs (high_p_pow hs n)
    ((cut_zero _).mp (by rw [map_sub, he, sub_self]))) hlt

lemma cut_nil {n : ℕ} (hn : 0 < n) (hs : 0 < s) (hx : High s x d)
    (he : s * e + n ≤ d) (hd : cut p n x ∣ cut p n y) :
    ∃ z : Ball p, Deep p z e ∧ ∃ a b, y = teich p z * a + p ^ n * b := by
  obtain ⟨z, hz, a, b, hz'⟩ := nil_rect hs hx hn he
  obtain ⟨c, hc⟩ := hd
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  obtain ⟨w, hw⟩ : (p : AinfC p) ^ n ∣ y - x * c :=
    (cut_zero _).mp (by rw [map_sub, map_mul, hc, sub_self])
  exact ⟨z, hz, a * c, w + b * c, by rw [sub_eq_iff_eq_add.mp hw, hz']; ring⟩

end WGauss
end OAI.NumberTheory.Langlands.WeightMonodromy.Period
