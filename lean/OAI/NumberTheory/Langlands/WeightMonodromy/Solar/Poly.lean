module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Stamp
public import Mathlib.Algebra.Polynomial.Basic
public import OAI.NumberTheory.Langlands.Bose.ProbeBasic
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Polynomial norm and archival bounds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open Polynomial Tensor

section Seminorm
variable {A : Type} [CommRing A] (m : RingSeminorm A) (r : ℝ)

/-- Weighted ℓ¹ norm of coefficients. -/
def total (p : A[X]) : ℝ :=
  p.sum (fun n a => m a * r ^ n)

variable {r} (hr : 0 ≤ r)
include hr

lemma tabs_total (p : A[X]) : Tabs (fun n => m (p.coeff n) * r ^ n) (total m r p) := by
  rw [total, Polynomial.sum_def]
  refine Tabs.off (fun _ => mul_nonneg (apply_nonneg m _) (pow_nonneg hr _))
    (fun n hn => ?_)
  simp only [Polynomial.mem_support_iff, not_not] at hn
  simp [hn]

lemma total_add (p q : A[X]) : total m r (p + q) ≤ total m r p + total m r q := by
  refine le_trans ?_ (add_le_add (tabs_total m hr p (p+q).support)
    (tabs_total m hr q (p+q).support))
  rw [total, Polynomial.sum_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [coeff_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (map_add_le_add ..) (pow_nonneg hr _)

lemma total_sum {ι : Type} (s : Finset ι) (p : ι → A[X]) :
    total m r (∑ i ∈ s, p i) ≤ ∑ i ∈ s, total m r (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [total, Polynomial.sum_def]
  | @insert i s h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h]
    exact (total_add m hr ..).trans (add_le_add le_rfl ih)

lemma total_mul (p q : A[X]) : total m r (p * q) ≤ total m r p * total m r q := by
  conv =>
    lhs; arg 3
    rw [← sum_monomial_eq p, ← sum_monomial_eq q, Polynomial.sum_def, Polynomial.sum_def,
      Finset.sum_mul]
  conv => rhs; rw [total, Polynomial.sum_def, Finset.sum_mul]
  refine (total_sum m hr ..).trans (Finset.sum_le_sum (fun i _ => ?_))
  rw [Finset.mul_sum]
  conv => rhs; rw [total, Polynomial.sum_def, Finset.mul_sum]
  refine (total_sum m hr ..).trans (Finset.sum_le_sum (fun j _ => ?_))
  rw [monomial_mul_monomial, total, sum_monomial_index _ _ (by simp), pow_add]
  exact (mul_le_mul_of_nonneg_right (map_mul_le_mul ..)
    (mul_nonneg (pow_nonneg hr _) (pow_nonneg hr _))).trans
    (le_of_eq (mul_mul_mul_comm ..))

def filmNorm (hr : 0 ≤ r) : RingSeminorm A[X] where
  toFun := total m r
  map_zero' := by simp [total, Polynomial.sum_def]
  neg' p := by simp [total, Polynomial.sum_def]
  add_le' := total_add m hr
  mul_le' := total_mul m hr

lemma filmNorm_C (a : A) : filmNorm m hr (C a) = m a := by
  change total m r (C a) = _
  simp [total, sum_C_index]

lemma filmNorm_one : filmNorm m hr 1 = m 1 := by simpa using filmNorm_C m hr 1

lemma filmNorm_X (hm : m 1 ≤ 1) : filmNorm m hr X ≤ r := by
  change total m r X ≤ _
  rw [total, sum_X_index (by simp), pow_one]
  exact mul_le_of_le_one_left hr hm

end Seminorm

open Bose Real

namespace Stamp
variable {A E : Type} [CommRing A] {d M : ℝ}

private lemma pow_le (m : RingSeminorm A) (hm : m 1 ≤ 1) (x : A) (n : ℕ) :
    m (x^n) ≤ m x ^ n := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (map_mul_le_mul ..).trans
      (mul_le_mul_of_nonneg_right ih (apply_nonneg m x))

lemma tap {m : RingSeminorm A} (hm : m 1 ≤ 1) (hd : 0 < d) {e e' : AffineEnd E}
    (he : e.1 = e'.1) (x : A) {q : ℝ} (hq : q < 1)
    (hx : m x * exp (M * (e'.2 - e.2)) ≤ q) :
    Stamp (M*d) m (tap d e x) (tap d e' x) (1-q)⁻¹ := by
  have hl := mul_nonneg (apply_nonneg m x) (exp_pos (M * (e'.2 - e.2))).le
  have hq' := hl.trans hx
  have ht : Tabs (fun n : ℕ => q ^ n) (1-q)⁻¹ := by
    intro s
    have h := hasSum_geometric_of_lt_one hq' hq
    exact (h.summable.sum_le_tsum s (fun i _ => pow_nonneg hq' _)).trans
      h.tsum_eq.le
  refine .mk (by simp [he]) (ht.mono (fun n => ?_))
  refine le_trans ?_ (pow_le_pow_left₀ hl hx n)
  rw [mul_pow]
  refine mul_le_mul (pow_le m hm x n) ?_ (ink_pos ..).le (pow_nonneg (apply_nonneg ..) _)
  simp [ink, ← exp_nat_mul]
  apply le_of_eq
  field_simp

def anchorLeg (d : ℝ) (e : AffineEnd E) : Sheet E ℕ :=
  .mk (.single e.1 (fun n : ℕ => -(n * (e.2 / d)))) id

lemma extract {m : RingSeminorm A} (hd : 0 < d) {e e' : AffineEnd E}
    {r : ℝ} (hr : 0 ≤ r) (hr' : exp (M * (e.2 - e'.2)) = r)
    (he : e.1 = e'.1)
    {x x' : Sheet E A[X]} {c}
    (h : Stamp (M*d) (filmNorm m hr) x x' c) :
    Stamp (M*d) m (x.zipWith (anchorLeg d e) (fun p n => p.coeff n))
      (x'.zipWith (anchorLeg d e') (fun p n => p.coeff n)) c := by
  refine h.fan (by simp [he]) (apply_nonneg m) ?_
  intro p
  refine (tabs_total m hr p).mono (fun n =>
    mul_le_mul_of_nonneg_left ?_ (apply_nonneg m _))
  apply le_of_eq
  rw [← hr', ← exp_nat_mul]
  simp only [ink, SFormat.single_score]
  congr 1
  field_simp
  ring

end Stamp

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
