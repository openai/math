module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Auxiliary
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Point

/-!
# Obstruction from auxiliary prime packets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric


open AddMonoidAlgebra Filter

variable {n h : ℕ} {ρ : ℝ} {F : ℤ[PairN]}

structure BlockOK (n : ℕ) (F : ℤ[PairN]) (h : ℕ) (q : Nat.Primes) (d : ℕ) : Prop where
  large : q.val * n ≤ d
  dvd : d ∣ n * h
  power : ∃ r : ℕ, r * (d / (h : ℝ)) = n ∧ F ∈ packetIdeal q.val ^ r

def reward (ρ : ℝ) (q : Nat.Primes) : ℝ := 0.98 * (ρ * Real.log q.val)

lemma arm {σ S : Set Nat.Primes} (hs : Plentiful σ)
    (hS : ∀ᶠ q in cofinite, q ∈ σ → q ∈ S)
    (hn : 0 < n) (hp : 0 < ρ) (C : ℝ) :
    ∃ h F, Auxiliary h F ∧ ∃ (P : Finset Nat.Primes) (d : Nat.Primes → ℕ),
      (∀ q ∈ P, q ∈ S ∧ BlockOK n F h q (d q)) ∧ C < ∑ q ∈ P, reward ρ q / d q := by
  let a := 0.98 * ρ / n
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨x, hx⟩ := exists_gt (max 2 (2 * C / a))
  obtain ⟨hx2, hxC⟩ := max_lt_iff.mp hx
  obtain ⟨P, hP, hi⟩ := hs S hS (x ^ 2)
  let y := Real.sqrt (∑ q ∈ P, Real.log q.val / q.val)
  have hy : x ≤ y := Real.le_sqrt_of_sq_le hi
  have hy0 : 0 ≤ y := by linarith
  have he : y ^ 2 = _ := Real.sq_sqrt ((sq_nonneg _).trans hi)
  let T := ⌈y⌉₊
  have ht : y ≤ T := Nat.le_ceil _
  have ht2 : 2 ≤ (T : ℝ) := by linarith
  have ht' : 2 ≤ T := by exact_mod_cast ht2
  obtain ⟨h, F, hF, hd⟩ := exists_auxiliary (fun q : P => q.val) T ht' (by
    rw [Finset.sum_coe_sort _ (fun q : Nat.Primes => Real.log q.val / q.val), ← he]
    exact pow_le_pow_left₀ hy0 ht _)
  refine ⟨h, F, hF, P, fun q => n * (q.val * T), ?_, ?_⟩
  · intro q hq
    beta_reduce
    obtain ⟨r, hr, hm⟩ := hd ⟨q, hq⟩
    change r * (q.val * T) = h at hr
    refine ⟨hP hq, ?_, ?_, r, ?_, hm⟩
    · rw [← mul_assoc, mul_comm q.val n]
      exact Nat.le_mul_of_pos_right _ (by omega)
    · rw [← hr]
      exact mul_dvd_mul_left _ (dvd_mul_left ..)
    · rw [← mul_div_assoc, div_eq_iff]
      · rw [← hr]
        push_cast
        ring
      · exact_mod_cast hF.pos.ne'
  · have ht3 : (T : ℝ) ≤ 2 * y := by linarith [Nat.ceil_lt_add_one hy0]
    calc
      C < y * a / 2 := by linarith [(div_lt_iff₀ ha).mp (hxC.trans_le hy)]
      _ ≤ a * y ^ 2 / T := by
        rw [le_div_iff₀ (by linarith : (0 : ℝ) < T)]
        linarith [mul_le_mul_of_nonneg_left ht3 (mul_nonneg hy0 ha.le)]

      _ = _ := by
        rw [he, Finset.mul_sum, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro q _
        beta_reduce
        simp only [Nat.cast_mul, reward, a, div_eq_mul_inv, mul_inv_rev]
        ring

open Finset

lemma block_total {N d : ℕ} (hd : 0 < d) (hm : d ∣ N) (loss : ℕ → ℝ) (c : ℝ)
    (h : ∀ i, i + d ≤ N → c ≤ ∑ j ∈ range d, loss (i + j)) :
    N * (c / d) ≤ ∑ i ∈ range N, loss i := by
  obtain ⟨k, rfl⟩ := hm
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ] at *
    rw [sum_range_add, Nat.cast_add, add_mul,
      mul_div_cancel₀ _ (show (d : ℝ) ≠ 0 by positivity)]
    exact add_le_add (ih fun i hi => h i (by omega)) (h _ le_rfl)

/-- The repeated leaks on full blocks, counted separately at each split prime,
cannot be paid from the cost of the starting cut. `a` bounds starting cost
per step, `b` the allowance per step; actual rank is `r`. -/
lemma obstruction {N : ℕ} (hN : 0 < N)
    (P : Finset Nat.Primes) (d : Nat.Primes → ℕ) {a b r : ℝ}
    (hd : ∀ q ∈ P, 0 < d q ∧ d q ∣ N)
    (hr : 0 < r)
    (many : a + b < ∑ q ∈ P, reward ρ q / d q)
    (deg : ℕ → ℝ)
    (loss : ℕ → Nat.Primes → ℝ)
    (pay : ∀ i < N, (∑ q ∈ P, loss i q) ≤ deg (i + 1) - deg i + b * r)
    (low : -(N * a * r) ≤ deg 0)
    (endpt : deg N ≤ 0)
    (block : ∀ q ∈ P, ∀ i, i + d q ≤ N →
      reward ρ q * r ≤ ∑ j ∈ range (d q), loss (i + j) q) :
    False := by
  have h : N * ((a + b) * r) < ∑ i ∈ range N, ∑ q ∈ P, loss i q := by
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_left
      (mul_lt_mul_of_pos_right many hr) (by positivity : 0 < (N : ℝ))) ?_
    rw [sum_mul, mul_sum, sum_comm (s := range N)]
    apply sum_le_sum
    intro q hq
    rw [div_mul_eq_mul_div]
    exact block_total (hd q hq).1 (hd q hq).2 (fun i => loss i q) _ (block q hq)
  replace h := h.trans_le (sum_le_sum fun i hi => pay i (mem_range.mp hi))
  rw [sum_add_distrib, sum_range_sub, sum_const, card_range, nsmul_eq_mul] at h
  linarith

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
