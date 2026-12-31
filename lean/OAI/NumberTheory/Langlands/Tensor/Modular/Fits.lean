module

public import OAI.NumberTheory.Langlands.Tensor.Modular.Round

/-!
# Budgeting for finite sums

Costs in bits (real).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Modular

/-- Counting bound on a (finite) type. -/
def Fits (ι : Type) (d : ℝ) : Prop :=
  (Nat.card ι : ℝ) ≤ (2 : ℝ)^d

/-- Total budget d covers the individual costs, i.e. exponentiated
costs sum to at most 2^d. -/
def Total {ι : Type} [Fintype ι] (cost : ι → ℝ) (d : ℝ) : Prop :=
  (∑ i, (2 : ℝ)^cost i) ≤ 2^d

variable {ι κ : Type} {b c d : ℝ}

theorem fits_iff [Fintype ι] :
    Fits ι b ↔ (Fintype.card ι : ℝ) ≤ (2 : ℝ)^b := by
  rw [Fits, Nat.card_eq_fintype_card]

theorem exists_fits (ι : Type) : ∃ b, 0 ≤ b ∧ Fits ι b :=
  exists_cost _

theorem two_pow_mono (le : b ≤ c) : (2 : ℝ)^b ≤ 2^c :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) le

namespace Fits

theorem mono (h : Fits ι b) (le : b ≤ c) : Fits ι c :=
  le_trans h (two_pow_mono le)

theorem of_card_le (h : Fits ι b) (le : Nat.card κ ≤ Nat.card ι) : Fits κ b :=
  le_trans (Nat.cast_le.mpr le) h

theorem subsingleton [Subsingleton ι] : Fits ι 0 := by
  rw [Fits, Real.rpow_zero]
  cases isEmpty_or_nonempty ι <;> simp

theorem empty [IsEmpty ι] : Fits ι b := by
  simp only [Fits, Nat.card_of_isEmpty, Nat.cast_zero]
  positivity

theorem bool : Fits Bool 1 := by norm_num [fits_iff]

theorem prod (h : Fits ι b) (k : Fits κ c) : Fits (ι × κ) (b+c) := by
  rw [Fits, Nat.card_prod, Nat.cast_mul, Real.rpow_add (by norm_num)]
  exact mul_le_mul h k (by positivity) (by positivity)

theorem arrow (h : Fits κ b) (ι : Type) [Finite ι] :
    Fits (ι → κ) (b*Nat.card ι) := by
  rw [Fits, Nat.card_fun, Nat.cast_pow, Real.rpow_mul_natCast (by norm_num)]
  exact pow_le_pow_left₀ (by positivity) h _

theorem pow (h : Fits ι b) (n : ℕ) : Fits (Fin n → ι) (b*n) := by
  simpa using h.arrow (Fin n)

theorem total [Fintype ι] (h : Fits ι b) (c : ℝ) :
    Total (fun _ : ι => c) (b+c) :=
  total_const_cost_le (by simpa only [Finset.card_univ] using fits_iff.mp h) c

end Fits

section

variable [Fintype ι] {f g : ι → ℝ}

theorem Total.mono (h : Total f b) (le : b ≤ c) : Total f c :=
  le_trans h (two_pow_mono le)

theorem Total.of_le (h : Total f b) (le : ∀ i, g i ≤ f i) : Total g b :=
  le_trans (Finset.sum_le_sum fun i _ => two_pow_mono (le i)) h

theorem Total.single (h : Total f b) (i) : f i ≤ b :=
  cost_le_total (Finset.mem_univ i) h

theorem Total.shift (h : Total f b) (c : ℝ) :
    Total (fun i => c + f i) (c+b) := by
  unfold Total
  simp only [Real.rpow_add (by norm_num : (0 : ℝ)<2), ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left h (by positivity)

variable {α : ι → Type} [∀ i, Finite (α i)]

theorem Total.sigma (h : Total f b) (k : ∀ i, Fits (α i) (f i)) :
    Fits (Sigma α) b := by
  rw [Fits, Nat.card_sigma, Nat.cast_sum]
  exact le_trans (Finset.sum_le_sum fun i _ => k i) h

theorem Fits.sigma (h : Fits ι b) (k : ∀ i, Fits (α i) c) :
    Fits (Sigma α) (b+c) :=
  (h.total c).sigma k
end

open Filter

/-- Linear slack pays a fixed cost eventually. -/
theorem slack (h : b < c) (d : ℝ) :
    ∀ᶠ n : ℕ in atTop, b*n + d ≤ c*n := by
  have e := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (d / (c-b)))
  filter_upwards [e] with n hn
  have : d ≤ (n : ℝ) * (c-b) := (div_le_iff₀ (by linarith)).mp hn
  linarith

/-- Linear positive budget eventually covers polynomial counts. -/
theorem slack_poly (h : 0 < b) (C : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, C*(n : ℝ)^k ≤ (2 : ℝ)^(b*n) := by
  have q : 1 < (2 : ℝ)^b := Real.one_lt_rpow (by norm_num) h
  have e := (tendsto_pow_const_div_const_pow_of_one_lt k q).const_mul C
  rw [mul_zero] at e
  filter_upwards [e.eventually (ge_mem_nhds zero_lt_one)] with n hn
  change C * (_ / _) ≤ 1 at hn
  rwa [← mul_div_assoc, div_le_iff₀ (by positivity), one_mul,
    ← Real.rpow_mul_natCast (by norm_num)] at hn

theorem slack_affine (h : 0 < b) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, (C*n+D)^k ≤ (2 : ℝ)^(b*n) := by
  filter_upwards [slack_poly h ((C+D)^k) k, eventually_ge_atTop 1] with n hn hn'
  rw [← mul_pow] at hn
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn'
  apply le_trans _ hn
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) k

end OAI.NumberTheory.Langlands.Tensor.Modular
