module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite-product averaging. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer

open scoped BigOperators Classical

variable {α : Type*} [Fintype α]

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem mixed {p g : α → ℝ} (h : ∑ x, g x * p x = 0)
    (i j : n) (hne : j ≠ i) :
    ∑ x : n → α, g (x i) * g (x j) * (∏ k, p (x k)) = 0 := by
  let f (k : n) (x : α) :=
    (if i = k then g x else 1) * (if j = k then g x else 1) * p x
  have z : ∏ k : n, ∑ x, f k x = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simpa [f, hne] using h
  simpa only [Fintype.prod_sum, f, Finset.prod_mul_distrib,
    Fintype.prod_ite_eq] using z

private theorem moment {p g : α → ℝ} (h : ∑ x, g x * p x = 0) :
    ∑ x : n → α, (∑ i, g (x i)) ^ 2 * (∏ k, p (x k)) =
      ∑ i, ∑ x : n → α, g (x i) ^ 2 * (∏ k, p (x k)) := by
  simp only [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm, Finset.sum_eq_single i]
  · intro j _ hne
    exact mixed h j i hne.symm
  · simp

variable {p : α → ℝ}

private theorem dev {g : α → ℝ} {k} (hk : ∀ x, g x ^ 2 ≤ k ^ 2)
    (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1) (hc : ∑ x, g x * p x = 0)
    {q : (n → α) → ℝ} (hq : ∀ x, 0 ≤ q x) (hs : ∀ x, q x ≤ ∏ i, p (x i)) :
    (∑ i, ∑ x : n → α, g (x i) * q x) ^ 2 ≤ Fintype.card n * k ^ 2 := by
  let P (x : n → α) := ∏ i, p (x i)
  have hP (x) : 0 ≤ P x := Finset.prod_nonneg (fun _ _ ↦ hp _)
  have e : ∑ x, P x = 1 := by
    unfold P
    simpa only [h1, Finset.prod_const_one] using
      (Fintype.prod_sum fun (_ : n) ↦ p).symm
  let f (x : n → α) := ∑ i, g (x i)
  have low : (∑ x, f x * q x) ^ 2 ≤ ∑ x, f x ^ 2 * q x := by
    let a := ∑ x, f x * q x
    have aux : 2*a * (∑ x, f x * q x) ≤ (∑ x, f x ^ 2 * q x) + a^2 * ∑ x, P x := by
      rw [Finset.mul_sum, Finset.mul_sum _ P, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun x _ ↦ ?_)
      have t := mul_nonneg (sq_nonneg (a - f x)) (hq x)
      have t' := mul_le_mul_of_nonneg_left (show q x ≤ P x from hs x) (sq_nonneg a)
      linarith only [t, t']
    rw [e] at aux
    unfold a at aux
    linarith only [aux]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  refine low.trans ?_
  calc
    _ ≤ ∑ x, f x ^ 2 * P x :=
      Finset.sum_le_sum (fun x _ ↦ mul_le_mul_of_nonneg_left (hs x) (sq_nonneg _))
    _ = ∑ i : n, ∑ x, g (x i) ^ 2 * P x := moment hc
    _ ≤ ∑ _i : n, ∑ x, k ^ 2 * P x :=
      Finset.sum_le_sum (fun i _ ↦ Finset.sum_le_sum (fun x _ ↦
        mul_le_mul_of_nonneg_right (hk (x i)) (hP x)))
    _ = _ := by rw [← Finset.mul_sum, e]; simp

/-- Any charge dominated by an iid law feels little tilt **on average**
when weighting a single factor. -/
public theorem average_tilt [Nonempty n] {w : α → ℝ} {k ε}
    (hw : ∀ x, 0 ≤ w x) (hk : ∀ x, w x ≤ k)
    (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1)
    {q : (n → α) → ℝ} (hq : ∀ x, 0 ≤ q x) (hs : ∀ x, q x ≤ ∏ i, p (x i))
    (he : 0 < ε) (hc : k ^ 2 ≤ Fintype.card n * ε ^ 2) :
    𝔼 i, ∑ x : n → α, w (x i) * q x ≤ (∑ x, w x * p x) * ∑ x, q x + ε := by
  let μ := ∑ x, w x * p x
  have hμ : 0 ≤ μ := Finset.sum_nonneg (fun x _ ↦ mul_nonneg (hw x) (hp x))
  have hμ' : μ ≤ k := calc
    _ ≤ ∑ x, k * p x :=
      Finset.sum_le_sum (fun x _ ↦ mul_le_mul_of_nonneg_right (hk x) (hp x))
    _ = k := by rw [← Finset.mul_sum, h1, mul_one]
  let g x := w x - μ
  have hsq (x) : g x ^ 2 ≤ k ^ 2 := by
    dsimp [g]
    exact sq_le_sq' (by linarith [hw x]) (by linarith [hk x])
  have hz : ∑ x, g x * p x = 0 := by
    simp only [g, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, mul_one]
    exact sub_self μ
  have e : (∑ i, ∑ x : n → α, g (x i) * q x) ≤ Fintype.card n * ε := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, sq (Fintype.card n : ℝ), mul_assoc]
    exact (dev hsq hp h1 hz hq hs).trans (mul_le_mul_of_nonneg_left hc (by positivity))
  simp only [g, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at e
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, div_le_iff₀ (by positivity)]
  unfold μ at e
  linarith only [e]

end OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer
