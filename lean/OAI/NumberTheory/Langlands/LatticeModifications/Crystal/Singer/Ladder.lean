module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Tune
public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Gamma
import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Prices

/-!
# Geometric score ladder

Cut at K, K/r, K/r², ... through K/rⁿ, then zero.
Give each cell (except the last) the exact weight at its lower cut.
The last cell gets a still higher weight so it can be excluded from
billing by a price cutoff on a product grid.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer

structure Ladder (d : ℕ) where
  K : ℝ
  r : ℝ
  hK : 0 < K
  hr : 1 < r
  hd : 0 < d

namespace Ladder
variable {d n : ℕ} (l : Ladder d)

def notch (i : ℕ) := l.K / l.r ^ i

def fee (i : ℕ) := levy d l.K * (l.r ^ d) ^ i

def low (i : Fin (n+2)) := if i.val ≤ n then l.notch i else 0

def high (i : Fin (n+2)) := l.notch (i.val - 1)

def μ (i : Fin (n+2)) :=
  gamma d (l.low i) - if i = 0 then 0 else gamma d (l.high i)

theorem rpos : 0 < l.r := zero_lt_one.trans l.hr

theorem rd : 1 < l.r ^ d := one_lt_pow₀ l.hr l.hd.ne'

theorem base : 0 < levy d l.K := levy_pos _ l.hK

theorem notch_pos (i) : 0 < l.notch i := div_pos l.hK (pow_pos l.rpos _)

theorem fee_pos (i) : 0 < l.fee i := mul_pos l.base (pow_pos (pow_pos l.rpos _) _)

theorem fee_mono : StrictMono l.fee := fun _ _ h ↦
  mul_lt_mul_of_pos_left (pow_lt_pow_right₀ l.rd h) l.base

theorem fee_eq (i) : l.fee i = levy d (l.notch i) := by
  unfold fee notch levy
  rw [div_pow, pow_right_comm l.r, div_div_eq_mul_div]
  ring

theorem low_nonneg (i : Fin (n+2)) : 0 ≤ l.low i := by
  unfold low
  split
  · exact (l.notch_pos _).le
  · exact le_rfl

theorem low_le_high (i : Fin (n+2)) : l.low i ≤ l.high i := by
  unfold low high
  split
  · exact div_le_div_of_nonneg_left l.hK.le (pow_pos l.rpos _)
      (pow_le_pow_right₀ l.hr.le (Nat.sub_le _ _))
  · exact (l.notch_pos _).le

@[simp] theorem low_zero : l.low (0 : Fin (n+2)) = l.K := by simp [low, notch]

@[simp] theorem low_last : l.low (Fin.last (n+1)) = 0 := by simp [low]

@[simp] theorem low_castSucc (i : Fin (n+1)) :
    l.low i.castSucc = l.notch i := by simp [low, Nat.le_of_lt_succ i.isLt]

theorem high_succ (i : Fin (n+1)) :
    l.high i.succ = l.low i.castSucc := by simp [high]

theorem μ_nonneg (i : Fin (n+2)) : 0 ≤ l.μ i := by
  unfold μ
  split
  · rw [sub_zero]
    exact gamma_nonneg _ (l.low_nonneg _)
  · exact (gamma_drop _ (l.low_nonneg _) (l.low_le_high i)).1

private theorem tel (f : Fin (n+2) → ℝ) :
    ∑ i : Fin (n+1), (f i.succ - f i.castSucc) = f (Fin.last _) - f 0 := by
  rw [Finset.sum_sub_distrib]
  linarith [Fin.sum_univ_castSucc f, Fin.sum_univ_succ f]

theorem total : ∑ i : Fin (n+2), l.μ i = 1 := by
  rw [Fin.sum_univ_succ]
  simp only [μ, Fin.succ_ne_zero, ↓reduceIte, high_succ]
  rw [tel (fun i ↦ gamma d (l.low i))]
  simp

private theorem tilted (i : Fin (n+1)) :
    l.fee i.succ * l.μ i.succ ≤
      l.r ^ d * (Real.exp (-l.low i.succ) - Real.exp (-l.low i.castSucc)) := by
  have h := (gamma_drop d (l.low_nonneg _) (l.low_le_high i.succ)).2
  unfold μ
  rw [ite_eq_right i.succ_ne_zero]
  apply (mul_le_mul_of_nonneg_left h (l.fee_pos _).le).trans
  rw [l.high_succ]
  have h' : l.fee i.succ * (l.low i.castSucc ^ d / d.factorial) = l.r ^ d := by
    have : l.fee i.succ = l.fee i * l.r ^ d := by simp [fee, pow_succ, mul_assoc]
    rw [this, low_castSucc, fee_eq, levy]
    have hi := l.notch_pos i
    field_simp
  rw [← h']
  exact le_of_eq (by ring)

theorem mean_bound (hbase : levy d l.K ≤ 1) :
    ∑ i : Fin (n+2), l.fee i * l.μ i ≤ gamma d l.K + l.r ^ d := by
  rw [Fin.sum_univ_succ]
  apply add_le_add
  · simpa [μ, fee] using
      mul_le_mul_of_nonneg_right hbase (gamma_nonneg d l.hK.le)
  apply (Finset.sum_le_sum fun i _ ↦ l.tilted i).trans
  rw [← Finset.mul_sum, tel (fun i ↦ Real.exp (-l.low i)), low_last, neg_zero, Real.exp_zero]
  exact mul_le_of_le_one_right (pow_pos l.rpos _).le (sub_le_self _ (Real.exp_pos _).le)

end Ladder
end OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer
