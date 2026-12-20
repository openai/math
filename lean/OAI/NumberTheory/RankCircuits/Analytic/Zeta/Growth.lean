module

public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Edge

/-! Order-one growth from factorial moments. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta


open Real
variable (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]

def bill (j : ℕ) : ℝ := (j+1 : ℝ) * 2^j

lemma le_bill (j : ℕ) : (2 : ℝ)^j ≤ bill j := by cash unfold [bill]

lemma one_le_bill (j : ℕ) : 1 ≤ bill j :=
  (one_le_pow₀ (by norm_num)).trans (le_bill j)

private lemma fac (j : ℕ) :
    Gamma (((2 : ℝ)^(j+2)) + 1) ≤ exp (8 * bill j) := by
  let n := 2^(j+2)
  have hn : (n : ℝ) = 2^(j+2) := by simp [n]
  rw [← hn, Gamma_nat_eq_factorial]
  calc
    _ ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
    _ ≤ exp (j+2) ^ n := by
      gcongr
      rw [hn, ← Nat.cast_ofNat (R := ℝ) (n := 2)]
      simpa [← exp_nat_mul] using
        pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num)
          (show 2 ≤ exp 1 by cash [Real.add_one_le_exp 1]) (j+2)
    _ ≤ _ := by rw [← exp_nat_mul, hn, exp_le_exp]; cash unfold [bill]

private lemma moment_bound :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ j : ℕ, ∃ x : ℝ, 4 * 2^j + 1 ≤ x ∧
      (moment K x).toReal ≤ exp (A * bill j) := by
  refine ⟨|C K| * 10 + copies K * 8 + |(logits K 2).re|, by positivity, fun j ↦ ?_⟩
  have hj : 1 ≤ (2 : ℝ)^j := one_le_pow₀ (by norm_num)
  let x := ((2 : ℝ)^(j+2) + 1) * k K
  have hlo : 4 * 2^j + 1 ≤ x := by cash [k_cases K] unfold [x]
  have hhi : x ≤ 10 * bill j := by cash [le_bill j, k_cases K] unfold [x]
  refine ⟨x,hlo,?_⟩
  rw [moment_real K (by cash), infFactor,
    show x / k K = 2^(j+2)+1 from mul_div_cancel_right₀ _ (k_pos K).ne']
  have hp : 0 < Gamma (((2 : ℝ)^(j+2)) + 1) := Gamma_pos_of_pos (by positivity)
  calc
    _ ≤ exp (|C K| * (10 * bill j)) * exp (8 * bill j)^copies K *
        exp (|(logits K 2).re| * bill j) := by
      gcongr
      · cash
      · cash [fac j]
      · have h := logits_anti K (by norm_num) (show 2 ≤ x by cash)
        norm_num at h
        cash [one_le_bill j]
    _ ≤ _ := by rw [← exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp]; cash

lemma growth : ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ) (s : ℂ), ‖s‖ ≤ 4 * 2^j →
    ‖xi K s‖ ≤ exp (C * bill j) := by
  obtain ⟨A,hA,h⟩ := moment_bound K
  have hp := pole_positive K
  refine ⟨A + 8 + (pole K + 2), by positivity, fun j s hs ↦ ?_⟩
  obtain ⟨x,hx,hm⟩ := h j
  have hj := one_le_bill j
  have hi := le_bill j
  have hs' : ‖s-1‖ ≤ ‖s‖ + 1 := by simpa using norm_sub_le s 1
  have hB := Real.add_one_le_exp (4*bill j)
  have he := core_bound K s (x := x) (by cash)
    (by cash [Complex.re_le_norm s]) (by cash [Complex.abs_re_le_norm s])
  have he' : ‖xi K s - pole K‖ ≤ 2 * exp ((A+8)*bill j) := by
    calc
      _ ≤ exp (4*bill j) * exp (4*bill j) * (exp (A*bill j) + exp (A*bill j)) :=
        he.trans (by gcongr <;> cash)
      _ = _ := by rw [← two_mul, mul_left_comm _ 2, ← exp_add, ← exp_add]; ring_nf
  have h1 : 1 ≤ exp ((A+8)*bill j) := Real.one_le_exp_iff.mpr (by cash)
  have h2 : pole K + 2 ≤ exp ((pole K + 2) * bill j) := by
    cash [Real.add_one_le_exp ((pole K + 2) * bill j)]
  have ht := norm_add_le (xi K s - pole K) (pole K)
  rw [sub_add_cancel, Complex.norm_real, Real.norm_of_nonneg hp.le] at ht
  rw [add_mul, exp_add]
  cash only [ht, hp, h1, h2, he']

end OAI.NumberTheory.RankCircuits.Zeta
