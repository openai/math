module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Center
import Mathlib.Algebra.Polynomial.Roots

/-!
# Interpolation with padded markers

Algebraic identities of `tests-interpolation`, construction High.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.High

open Finset Polynomial


def bitTerm (Q : ℤ) (n i : ℕ) : ℤ[X] :=
  C (n.choose i : ℤ) * (X ^ i * (C Q - X) ^ (n - i))

lemma bitTerm_sum (Q : ℤ) (n : ℕ) :
    ∑ i ∈ range (n + 1), bitTerm Q n i = C (Q ^ n) := by
  simp_rw [bitTerm, C_eq_natCast, mul_comm ((Nat.cast _ : ℤ[X]))]
  rw [← add_pow, add_sub_cancel, map_pow]

variable (k : ℕ) (Q : ℤ)

/-- Hermite interpolation polynomial: 0 at 0, `Q^(4k)` at `Q`,
both contacts of multiplicity at least `2k`. -/
def hermite : ℤ[X] :=
  ∑ i ∈ Ico (2*k) (4*k+1), bitTerm Q (4*k) i

lemma hermite_deg : (hermite k Q).natDegree ≤ 4*k := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  replace hi := mem_Ico.mp hi
  unfold bitTerm
  refine (natDegree_mul_le).trans ?_
  rw [natDegree_C, zero_add]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_X_pow, natDegree_pow]
  have hx : (C Q - X).natDegree ≤ 1 := natDegree_sub_le _ _ |>.trans (by simp)
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ hx) i).trans (by omega)

lemma hermite_vanish {e : ℤ} (he : e = 0 ∨ e = 1) {i : ℕ} (hi : i < 2*k) :
    (taylor (Q * e) (hermite k Q)).coeff i = (C (Q ^ (4*k) * e)).coeff i := by
  rw [← sub_eq_zero, ← coeff_sub]
  apply X_pow_dvd_iff.mp _ i hi
  rcases he with h | h <;> subst e
  · simp only [mul_zero, map_zero, taylor_zero, sub_zero]
    exact dvd_sum fun j hj => dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (pow_dvd_pow _ (mem_Ico.mp hj).1) _) _
  · simp only [mul_one]
    rw [← taylor_C Q, ← bitTerm_sum,
      ← sum_range_add_sum_Ico (m := 2*k) _ (by omega), hermite, map_add, sub_add_eq_sub_sub_swap,
      sub_self, zero_sub, dvd_neg, map_sum]
    apply dvd_sum
    intro j hj
    replace hj := mem_range.mp hj
    rw [bitTerm, taylor_mul, taylor_mul, taylor_pow, taylor_pow, map_sub, taylor_C, taylor_C,
      taylor_X, sub_add_eq_sub_sub_swap, sub_self, zero_sub]
    apply dvd_mul_of_dvd_right
    apply dvd_mul_of_dvd_right
    rw [neg_pow]
    apply dvd_mul_of_dvd_right
    exact pow_dvd_pow _ (by omega)

variable (γ : ℤ)

def padTerm (j : ℕ) : ℤ[X] :=
  C (γ ^ j) * taylor (-γ) (hasseDeriv j (hermite k Q))

lemma coeff_taylor_hasse (p : ℤ[X]) (a : ℤ) (i j : ℕ) :
    (taylor a (hasseDeriv j p)).coeff i =
      (i+j).choose i * (taylor a p).coeff (i+j) := by
  rw [taylor_coeff, taylor_coeff, ← LinearMap.comp_apply, hasseDeriv_comp]
  simp

/-- Corrected interpolator with contacts shifted by `γ`. -/
def padded : ℤ[X] :=
  ∑ j ∈ range k, padTerm k Q γ j

lemma padded_deg : (padded k Q γ).natDegree ≤ 4*k := by
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => natDegree_mul_le.trans ?_
  rw [natDegree_C, zero_add, natDegree_taylor]
  exact (natDegree_hasseDeriv_le _ _).trans ((Nat.sub_le ..).trans (hermite_deg k Q))

lemma padded_vanish {e : ℤ} (he : e = 0 ∨ e = 1) {i : ℕ} (hi : i < k) :
    (taylor (Q * e + γ) (padded k Q γ)).coeff i = (C (Q ^ (4*k) * e)).coeff i := by
  simp_rw [padded, map_sum, padTerm, taylor_mul, taylor_C, taylor_taylor,
    add_neg_cancel_right, finsetSum_coeff, coeff_C_mul, coeff_taylor_hasse]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · simpa using hermite_vanish k Q he (i := i) (by omega)
  · intro j hj hj0
    rw [hermite_vanish k Q he (by simp at hj; omega), coeff_C, ite_eq_right (by omega), mul_zero,
      mul_zero]

lemma pad_tail :
    hermite k Q - padded k Q γ = ∑ j ∈ Ico k (4*k+1), padTerm k Q γ j := by
  rw [sub_eq_iff_eq_add', padded, sum_range_add_sum_Ico _ (by omega)]
  apply Polynomial.funext
  intro x
  conv_lhs => rw [← show γ + (x + -γ) = x by ring, ← taylor_eval,
    eval_eq_sum_range' (p := taylor (x + -γ) (hermite k Q)) (n := 4*k+1) (by
      rw [natDegree_taylor]
      exact Nat.lt_succ_iff.mpr (hermite_deg ..))]
  simp only [taylor_coeff, eval_finsetSum, padTerm, eval_mul, eval_C, taylor_eval]
  exact sum_congr rfl fun _ _ => mul_comm _ _

/-- Correction coefficients. Depend only on pad (hence corrections peel). -/
def correction : ℕ → ℤ :=
  (hermite k Q - padded k Q γ).coeff

def centered (e : ℤ) : ℕ → ℤ :=
  (taylor (Q * e + γ) (padded k Q γ) - C (Q ^ (4*k) * e)).coeff

/-- Two expressions for the per-bit output: LHS for size and correction peeling,
RHS for activation. -/
lemma interpolate (L : ℕ → ℤ) {e : ℤ} (he : e = 0 ∨ e = 1) :
    Q ^ (4*k) * e * L 0 + ∑ i ∈ range (4*k+1), correction k Q γ i * L i =
    (∑ i ∈ range (4*k+1), (hermite k Q).coeff i * L i) -
    ∑ i ∈ Ico k (4*k+1), centered k Q γ e i * center (Q*e+γ) L i := by
  have hl : (hermite k Q - padded k Q γ).natDegree < 4*k+1 :=
    Nat.lt_succ_iff.mpr ((natDegree_sub_le ..).trans
      (max_le (hermite_deg ..) (padded_deg ..)))
  have hr : (taylor (Q*e+γ) (padded k Q γ) - C (Q ^ (4*k) * e)).natDegree < 4*k+1 := by
    refine Nat.lt_succ_iff.mpr ((natDegree_sub_le ..).trans ?_)
    rw [natDegree_C, natDegree_taylor]
    exact max_le (padded_deg ..) (Nat.zero_le _)
  have hz : ∑ i ∈ range k, centered k Q γ e i * center (Q*e+γ) L i = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [centered, coeff_sub, padded_vanish _ _ _ he (mem_range.mp hi), sub_self, zero_mul]
  apply Eq.trans _ (congrArg (_ - ·) (show (0 : ℤ) + _ = _ from zero_add _))
  rw [← hz, sum_range_add_sum_Ico _ (by omega)]
  unfold correction centered
  rw [← moment_eq L hl, ← moment_eq L (Nat.lt_succ_iff.mpr (hermite_deg ..)),
    ← moment_eq _ hr, ← moment_taylor, map_sub (taylor _), taylor_taylor, taylor_C,
    neg_add_cancel, taylor_zero, map_sub, map_sub, moment_C]
  ring

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.High
