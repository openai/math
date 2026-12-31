module

public import OAI.NumberTheory.Langlands.WittFrobenius
public import OAI.NumberTheory.Langlands.BallMap

import OAI.NumberTheory.Langlands.Witt.CarryBall
import OAI.NumberTheory.Langlands.Witt.Laurent.DigitTerm

/-!
# Bounds for carries

For addition at digit k the norm is bounded by the largest digit
norm through k. For multiplication we use finite subsums to reduce
to multiplication by a single-digit monomial, giving control of
digit k by all products with total index ≤ k.
-/

namespace OAI.NumberTheory.Langlands.Witt.Laurent

open Langlands

variable {p : ℕ} [Fact p.Prime]
variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [NormOneClass R]
  [NormPowClass R] [CharP R p] [PerfectRing R p]
variable {x y : Laurent p R} {c d : ℝ}

omit [IsUltrametricDist R] [NormOneClass R] [NormPowClass R] in
private lemma ball_shift (a : ℤ) (w : WittVector p R) :
    (∀ i, ‖(pz p R a * of w).digit i‖ ≤ c) ↔ ∀ j, ‖w.digit j‖ ≤ c := by
  simp only [digit_pz_mul]
  constructor
  · intro h j
    simpa using h (j+a)
  · intro h i
    by_cases hi : i-a < 0
    · rw [digit_of_neg _ hi, norm_zero]
      exact (norm_nonneg _).trans (h 0)
    · rw [← Int.toNat_of_nonneg (not_lt.mp hi), digit_of_nat]
      exact h _

public lemma digit_add_le (hx : ∀ i, ‖x.digit i‖ ≤ c) (hy : ∀ i, ‖y.digit i‖ ≤ c) (i) :
    ‖(x+y).digit i‖ ≤ c := by
  obtain ⟨a, ha⟩ := x.exists_fil
  obtain ⟨b, hb⟩ := y.exists_fil
  obtain ⟨u,rfl⟩ := fil_iff.mp (ha.weaken (min_le_left a b))
  obtain ⟨v,rfl⟩ := fil_iff.mp (hb.weaken (min_le_right a b))
  rw [ball_shift] at hx hy
  rw [← mul_add, ← map_add]
  exact (ball_shift _ _).mpr (ball_add hx hy) i

public lemma digit_neg_le (hx : ∀ i, ‖x.digit i‖ ≤ c) (i) :
    ‖(-x).digit i‖ ≤ c := by
  obtain ⟨a, ha⟩ := x.exists_fil
  obtain ⟨u,rfl⟩ := fil_iff.mp ha
  rw [ball_shift] at hx
  rw [← mul_neg, ← map_neg]
  exact (ball_shift _ _).mpr (ball_neg hx) i

variable {k : ℤ}

omit [IsUltrametricDist R] [NormOneClass R] [NormPowClass R] in
private lemma truncate (hx : ∀ i ≤ k, ‖x.digit i‖ ≤ c) :
    ∃ z, (x-z).Fil (k+1) ∧ ∀ i, ‖z.digit i‖ ≤ c := by
  obtain ⟨z,hz⟩ := exists_mask (· ≤ k) x
  refine ⟨z, fil_sub_iff.mpr (fun i hi => ?_), fun i => ?_⟩
  · rw [hz, ite_eq_left (by omega)]
  · rw [hz]
    split
    · exact hx i ‹_›
    · rw [norm_zero]; exact (norm_nonneg _).trans (hx k le_rfl)

public lemma digit_add_le' (hx : ∀ i ≤ k, ‖x.digit i‖ ≤ c) (hy : ∀ i ≤ k, ‖y.digit i‖ ≤ c) :
    ‖(x+y).digit k‖ ≤ c := by
  obtain ⟨u, hu, hu'⟩ := truncate hx
  obtain ⟨v, hv, hv'⟩ := truncate hy
  have h : (x+y-(u+v)).Fil (k+1) := by rw [add_sub_add_comm]; exact hu.add hv
  rw [fil_sub_iff.mp h k (by omega)]
  exact digit_add_le hu' hv' k

public lemma digit_neg_le' (hx : ∀ i ≤ k, ‖x.digit i‖ ≤ c) :
    ‖(-x).digit k‖ ≤ c := by
  obtain ⟨u, hu, hu'⟩ := truncate hx
  have h : (-x - -u).Fil (k+1) := by simpa [neg_sub, sub_eq_add_neg, add_comm] using hu.neg
  rw [fil_sub_iff.mp h k (by omega)]
  exact digit_neg_le hu' k

public lemma digit_sum_le {ι : Type*} (s : Finset ι) (f : ι → Laurent p R) (hc : 0 ≤ c)
    (h : ∀ a ∈ s, ∀ i ≤ k, ‖(f a).digit i‖ ≤ c) :
    ‖(∑ a ∈ s, f a).digit k‖ ≤ c := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simpa using hc
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact digit_add_le' (h a (Finset.mem_insert_self _ _))
      (fun _ hi => ih (fun b hb _ hj => h b (Finset.mem_insert_of_mem hb) _ (hj.trans hi)))

public lemma digit_mul_le' (h : ∀ i j, i+j ≤ k → ‖x.digit i * y.digit j‖ ≤ c) :
    ‖(x*y).digit k‖ ≤ c := by
  have hc := (norm_nonneg _).trans (h k 0 (by omega))
  obtain ⟨b, hb⟩ := y.exists_fil
  obtain ⟨s, hs⟩ := x.exists_fil_sub_sum_digitTerm (k+1-b)
  have hx := hs.mul hb
  rw [sub_mul, Finset.sum_mul, sub_add_cancel] at hx
  rw [fil_sub_iff.mp hx k (by omega)]
  refine digit_sum_le _ _ hc (fun i _ j hj => ?_)
  rw [digit_digitTerm_mul]
  exact h i (j-i) (by omega)

public lemma digit_mul_le (hx : ∀ i, ‖x.digit i‖ ≤ c) (hy : ∀ i, ‖y.digit i‖ ≤ d) (i) :
    ‖(x*y).digit i‖ ≤ c*d :=
  digit_mul_le' fun _ _ _ => (norm_mul_le _ _).trans
    (mul_le_mul (hx _) (hy _) (norm_nonneg _) ((norm_nonneg _).trans (hx 0)))

private lemma finite_max {ι : Type*} (P : ι → Prop) (f : ι → ℝ)
    (S : Finset ι) (hs : ∃ i, P i ∧ 0 ≤ f i)
    (ds : ∀ i, P i → i ∉ S → f i = 0) :
    ∃ i, P i ∧ ∀ j, P j → f j ≤ f i := by
  classical
  obtain ⟨i,hi,hi0⟩ := hs
  let T := (insert i S).filter P
  have hi' : i ∈ T := by simp [T, hi]
  obtain ⟨a, ha, h⟩ := T.exists_max_image f ⟨i,hi'⟩
  refine ⟨a, (Finset.mem_filter.mp ha).2, fun j hj => ?_⟩
  by_cases hjs : j ∈ S
  · exact h j (by simp [T, hj, hjs])
  · rw [ds j hj hjs]
    exact hi0.trans (h i hi')

public lemma exists_digit_add_le (x y : Laurent p R) (k : ℤ) :
    ∃ i ≤ k, ‖(x+y).digit k‖ ≤ max ‖x.digit i‖ ‖y.digit i‖ := by
  obtain ⟨a, ha⟩ := x.exists_fil
  obtain ⟨b, hb⟩ := y.exists_fil
  let f i := max ‖x.digit i‖ ‖y.digit i‖
  have d (i) (hi : i ≤ k) (hne : i ∉ Finset.Icc (min a b) k) : f i = 0 := by
    rw [Finset.mem_Icc] at hne
    simp [f, ha i (by omega), hb i (by omega)]
  obtain ⟨i, hi, h⟩ := finite_max (· ≤ k) f _ ⟨k, le_rfl, le_max_of_le_left (norm_nonneg _)⟩ d
  exact ⟨i, hi, digit_add_le' (fun j hj => (le_max_left _ _).trans (h j hj))
    (fun j hj => (le_max_right _ _).trans (h j hj))⟩

public lemma exists_digit_mul_le (x y : Laurent p R) (k : ℤ) :
    ∃ i j, i+j ≤ k ∧ ‖(x*y).digit k‖ ≤ ‖x.digit i * y.digit j‖ := by
  obtain ⟨a, ha⟩ := x.exists_fil
  obtain ⟨b, hb⟩ := y.exists_fil
  let f (i : ℤ × ℤ) := ‖x.digit i.1 * y.digit i.2‖
  let S := (Finset.Icc a (k-b)) ×ˢ (Finset.Icc b (k-a))
  have d (i : ℤ × ℤ) (hi : i.1+i.2 ≤ k) (hne : i ∉ S) : f i = 0 := by
    simp only [S, Finset.mem_product, Finset.mem_Icc] at hne
    by_cases h : i.1 < a
    · simp [f, ha i.1 h]
    · simp [f, hb i.2 (by omega)]
  obtain ⟨i, hi, h⟩ := finite_max (fun i => i.1+i.2 ≤ k) f S
    ⟨(k,0), by simp, norm_nonneg _⟩ d
  exact ⟨i.1, i.2, hi, digit_mul_le' (fun j j' => h (j,j'))⟩

end OAI.NumberTheory.Langlands.Witt.Laurent
