module
public import OAI.Yamabe.TorusCap.Hexagonal.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace OAI

/-!
Frequencies for the marked flat torus and the positive rate
`mu k` (modified radial frequency) used in the collar Poisson operator.
-/

public section
noncomputable section
namespace Yamabe.Boundary

open TorusCap
open scoped Real

@[expose] def freq (k : Fin 3 → ℤ) (v : Fin 3 → ℝ) : ℝ :=
  2 * π * ∑ i, (k i : ℝ) * v i

@[expose] def mu (k : Fin 3 → ℤ) : ℝ :=
  Real.sqrt (1 + ∑ i, (freq k (Hexagonal.e i)) ^ 2)

@[simp] lemma freq_zero (v) : freq 0 v = 0 := by simp [freq]

@[simp] lemma freq_neg (k v) : freq (-k) v = -freq k v := by simp [freq, Finset.sum_neg_distrib]

lemma mu_sq (k) : (mu k)^2 = 1 + ∑ i, (freq k (Hexagonal.e i)) ^ 2 :=
  Real.sq_sqrt (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => sq_nonneg _))

lemma one_le_mu (k) : 1 ≤ mu k :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))

lemma mu_pos (k) : 0 < mu k := lt_of_lt_of_le zero_lt_one (one_le_mu k)

@[simp] lemma mu_zero : mu 0 = 1 := by simp [mu]

@[simp] lemma mu_neg (k) : mu (-k) = mu k := by simp [mu]

lemma abs_freq_e_le (k i) : |freq k (Hexagonal.e i)| ≤ mu k := by
  refine le_of_sq_le_sq ?_ (mu_pos k).le
  rw [mu_sq, sq_abs]
  exact (Finset.single_le_sum (f := fun i => (freq k (Hexagonal.e i)) ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)

lemma abs_freq_le (k v) :
    |freq k v| ≤ (2 * π * ∑ i, |v i|) * (1 + ‖k‖) := by
  rw [freq, abs_mul, abs_of_pos (show 0 < 2 * π by positivity), mul_assoc (2 * π)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_comm, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, ← Int.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm _ _).trans
    (le_add_of_nonneg_left zero_le_one)) (abs_nonneg _)

lemma mu_bound : ∃ C : ℝ, 0 < C ∧ ∀ k, mu k ≤ C * (1 + ‖k‖) := by
  let p (i) := 2 * π * ∑ j, |Hexagonal.e i j|
  have hp : 0 ≤ ∑ i, (p i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨Real.sqrt (1 + ∑ i, (p i)^2), by positivity, fun k => ?_⟩
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mu_sq, mul_pow, Real.sq_sqrt (by positivity), add_mul, one_mul, Finset.sum_mul]
  refine add_le_add (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))
    (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_pow, ← sq_abs (freq k _)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_freq_le ..) _

lemma freq_hex (k v) : freq k v = ∑ i, Hexagonal.hex v i * freq k (Hexagonal.e i) := by
  let l : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    ⟨⟨freq k, by simp [freq, mul_add, Finset.sum_add_distrib]⟩, by
      intro r x
      change freq k (r • x) = r * freq k x
      simp [freq, Finset.mul_sum, mul_left_comm]⟩
  have h : v = ∑ i, (Hexagonal.hex v i) • Hexagonal.e i := by
    apply Hexagonal.hex.injective
    rw [map_sum]
    simp only [map_smul, Hexagonal.hex_e]
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  change l v = ∑ i, Hexagonal.hex v i * l (Hexagonal.e i)
  simpa using congrArg l h

lemma bound_mu : ∃ C : ℝ, 0 < C ∧ ∀ k, 1 + ‖k‖ ≤ C * mu k := by
  let p (i : Fin 3) := ∑ j, |Hexagonal.hex (Pi.single i 1) j|
  have hp (i) : 0 ≤ p i := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hp' : 0 ≤ ∑ i, p i := Finset.sum_nonneg fun i _ => hp _
  refine ⟨1 + ∑ i, p i, by positivity, fun k => ?_⟩
  rw [add_mul, one_mul]
  refine add_le_add (one_le_mu _)
    ((pi_norm_le_iff_of_nonneg (mul_nonneg hp' (mu_pos k).le)).mpr fun i => ?_)
  calc
    ‖k i‖ ≤ |freq k (Pi.single i 1)| := by
      simp [freq, Pi.single_apply, abs_mul, abs_of_pos Real.pi_pos, Int.norm_eq_abs]
      exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.two_le_pi])
    _ ≤ p i * mu k := by
      unfold p
      rw [freq_hex, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_freq_e_le ..) (abs_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun i _ => hp i) (Finset.mem_univ i)) (mu_pos k).le

end Yamabe.Boundary

end

end

end OAI
