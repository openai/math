module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source.Circle
public import OAI.NumberTheory.Langlands.PNT.Primes
import OAI.NumberTheory.Langlands.PNT.Operations

/-!
# Peak lower bound by nonnegative mixed moments

Expand |(z+1)/2|^(2n). Keep just one diagonal term of
inverse polynomial mass.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source

open PNT
open scoped ComplexConjugate

private def step (n i : ℕ) : ℝ := n.choose i / (2 : ℝ) ^ n

private lemma sg (n i) : 0 ≤ step n i := by unfold step; positivity

private lemma high (n : ℕ) :
    ∃ i ∈ Finset.range (n + 1), 1 ≤ (n + 1 : ℝ) * step n i := by
  let s := Finset.range (n + 1)
  obtain ⟨i, hi, h⟩ := Finset.exists_max_image s (step n)
    (Finset.nonempty_range_iff.mpr (by omega))
  refine ⟨i, hi, ?_⟩
  calc
    (1 : ℝ) = ∑ j ∈ s, step n j := by
      simp [s, step, ← Finset.sum_div, ← Nat.cast_sum, Nat.sum_range_choose]
    _ ≤ ∑ _j ∈ s, step n i := Finset.sum_le_sum h
    _ = _ := by simp [s]

private lemma spread (n : ℕ) (z : ℂ) :
    ((z + 1) / 2) ^ n = ∑ i ∈ Finset.range (n + 1), (step n i : ℂ) * z ^ i := by
  rw [div_pow, add_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [step]
  ring

private lemma spread_sq (n : ℕ) (z : ℂ) :
    (peak z : ℂ) ^ n =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        (step n i * step n j : ℝ) • (z ^ i * conj z ^ j) := by
  let y := (z + 1) / 2
  have eq : (peak z : ℂ) = y * conj y := by
    rw [mul_comm, ← Complex.normSq_eq_conj_mul_self]
    rw [peak, Complex.normSq_eq_norm_sq]
  rw [eq, mul_pow, ← map_pow, spread, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_pow, Complex.conj_ofReal, Complex.real_smul, Complex.ofReal_mul]
  ring

public lemma peak_power (f : Nat.Primes → ℂ) (D : ℕ)
    (mixed : ∀ i j : ℕ, ∃ d : ℝ, 0 ≤ d ∧
      HasPNT primes (fun p ↦ f p ^ i * conj (f p) ^ j) (d : ℂ) ∧
      (i = j → 1 ≤ (i + 1 : ℝ) ^ D * d))
    (n : ℕ) :
    ∃ c : ℂ, HasPNT primes (fun p ↦ (peak (f p) : ℂ) ^ n) c ∧ 1 ≤ (n + 1 : ℝ) ^ (2 + D) * ‖c‖ := by
  choose d hd P diag using mixed
  let s := Finset.range (n + 1)
  let g i j := (step n i * step n j) * d i j
  let c := ∑ i ∈ s, ∑ j ∈ s, g i j
  have gpos i j : 0 ≤ g i j := mul_nonneg (mul_nonneg (sg ..) (sg ..)) (hd i j)
  refine ⟨c, ?_, ?_⟩
  · simp_rw [spread_sq]
    unfold c
    push_cast
    refine HasPrimeLaw.sum fun i _ ↦ HasPrimeLaw.sum fun j _ ↦ ?_
    unfold g
    rw [Complex.ofReal_mul, ← Complex.real_smul]
    exact (P i j).smul _
  obtain ⟨i, hi, h⟩ := high n
  have le : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have big : 1 ≤ (n + 1 : ℝ) ^ D * d i i := (diag i i rfl).trans
    (mul_le_mul_of_nonneg_right (by gcongr) (hd i i))
  have single : g i i ≤ c := calc
    _ ≤ ∑ j ∈ s, g i j := Finset.single_le_sum (fun j _ ↦ gpos i j) hi
    _ ≤ _ := Finset.single_le_sum
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ gpos i j) hi
  calc
    _ ≤ ((n + 1 : ℝ) * step n i) ^ 2 * ((n + 1 : ℝ) ^ D * d i i) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ h) big
    _ = (n + 1 : ℝ) ^ (2 + D) * g i i := by unfold g; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (single.trans (by simpa using le_abs_self c))
      (by positivity)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source
