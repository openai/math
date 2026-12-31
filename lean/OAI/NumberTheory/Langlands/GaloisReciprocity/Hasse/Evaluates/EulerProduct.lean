module

public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Evaluating a formal Euler product
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse

open PowerSeries Filter

def Evaluates (x : ℂ) (P : PowerSeries ℂ) (y : ℂ) : Prop :=
  HasSum (fun n => coeff n P * x^n) y

namespace Evaluates

variable {x y z : ℂ} {P Q : PowerSeries ℂ}

lemma unique (h : Evaluates x P y) (k : Evaluates x P z) : y = z := HasSum.unique h k

lemma polynomial (p : Polynomial ℂ) : Evaluates x p (p.eval x) := by
  simp only [Evaluates, Polynomial.coeff_coe, Polynomial.eval_eq_sum_range]
  apply hasSum_sum_of_ne_finset_zero
  intro b hb
  simp at hb
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hb, zero_mul]

lemma one : Evaluates x 1 1 := by simpa using polynomial (x := x) 1

lemma mul (h : Evaluates x P y) (k : Evaluates x Q z) :
    Evaluates x (P*Q) (y*z) := by
  unfold Evaluates at *
  have a := h.summable.norm
  have b := k.summable.norm
  rw [← h.tsum_eq, ← k.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm a b]
  convert! (summable_norm_sum_mul_antidiagonal_of_summable_norm a b).of_norm.hasSum using 1
  funext n
  rw [coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [← Finset.mem_antidiagonal.mp hij, pow_add]
  ring

lemma prod {ι : Type*} {s : Finset ι} {p : ι → PowerSeries ℂ} {y : ι → ℂ}
    (h : ∀ i ∈ s, Evaluates x (p i) (y i)) :
    Evaluates x (∏ i ∈ s, p i) (∏ i ∈ s, y i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact mul (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

lemma geometric (a : ℂ) (h : ‖a * x‖ < 1) :
    Evaluates x (1 - C a * X)⁻¹ (1 - a * x)⁻¹ := by
  let G := (1 - C a * X)⁻¹
  have e : G = 1 + C a * G * X := by
    have : (1 - C a * X) * G = 1 := PowerSeries.mul_inv_cancel _ (by simp)
    rw [← this]
    ring
  have p (n) : coeff n G = a^n := by
    induction n with
    | zero => simp [G]
    | succ n ih => rw [e]; simp [ih, pow_succ']
  unfold G at p
  simp only [Evaluates, p, ← mul_pow]
  exact hasSum_geometric_of_norm_lt_one h

lemma inv_polynomial (s : Multiset ℂ) (h : ∀ a ∈ s, ‖a*x‖ < 1) :
    let p : Polynomial ℂ := (s.map fun a => 1 - Polynomial.C a * Polynomial.X).prod
    Evaluates x (p : PowerSeries ℂ)⁻¹ (p.eval x)⁻¹ := by
  induction s using Multiset.induction with
  | empty => simpa using one
  | cons a s ih =>
    have t := (ih (fun b hb => h b (by simp [hb]))).mul (geometric a (h a (by simp)))
    simpa [PowerSeries.mul_inv_rev] using t

open scoped ComplexOrder

private lemma le_insert {d : ℕ} (hd : 0 < d)
    (h : ∀ n, 0 ≤ coeff n P) (n : ℕ) :
    coeff n P ≤ coeff n ((1 - X^d)⁻¹ * P) := by
  let T := (1 - X^d)⁻¹ * P
  have e : T = P + X^d * T := by
    rw [← sub_eq_iff_eq_add, ← one_sub_mul, show T = (1 - X^d)⁻¹ * P from rfl, ← mul_assoc,
      PowerSeries.mul_inv_cancel _ (by simp [hd.ne']), one_mul]
  change _ ≤ coeff n T
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [e, map_add, coeff_X_pow_mul']
    apply le_add_of_nonneg_right
    split
    · exact (h _).trans (ih _ (by omega))
    · exact le_rfl

variable {ι : Type*} (d : ι → ℕ) (hd : ∀ i, 0 < d i)

include hd

private lemma le_many (h : ∀ n, 0 ≤ coeff n P) (s : Finset ι) (n) :
    coeff n P ≤ coeff n ((∏ i ∈ s, (1 - X^(d i))⁻¹) * P) := by
  classical
  induction s using Finset.induction generalizing n with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, mul_assoc]
    exact (ih n).trans (le_insert (hd i) (fun j => (h j).trans (ih j)) n)

/-- Evaluation transfers a formal zeta product into actual convergence. -/
theorem eulerProduct (h : Evaluates x P y)
    (c : ∀ n, ∀ᶠ s : Finset ι in atTop,
      coeff n (∏ i ∈ s, (1 - X^(d i))⁻¹) = coeff n P) :
    HasProd (fun i => (1 - x^(d i))⁻¹) y := by
  classical
  let f (i) : PowerSeries ℂ := 1 - X^d i
  let T (s : Finset ι) := ∏ i ∈ s, (f i)⁻¹
  have nn (n) : 0 ≤ coeff n (1 : PowerSeries ℂ) := by
    rw [coeff_one]; split <;> simp
  have nnT s n : 0 ≤ coeff n (T s) := by
    refine (nn n).trans ?_
    simpa only [mul_one] using le_many d hd nn s n
  let r s (n : ℕ) := coeff n (T s) * x^n
  have bound (s) (n : ℕ) : ‖r s n‖ ≤ ‖coeff n P * x^n‖ := by
    have le : coeff n (T s) ≤ coeff n P := by
      obtain ⟨t,ht,hst⟩ := ((c n).and (eventually_ge_atTop s)).exists
      have := le_many d hd (nnT s) (t \ s) n
      unfold T f at this
      rwa [Finset.prod_sdiff hst, ht] at this
    simp only [r, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have ne := (nnT s n).trans le
    rw [Complex.eq_coe_norm_of_nonneg (nnT s n),
      Complex.eq_coe_norm_of_nonneg ne] at le
    exact le.1
  unfold Evaluates at h
  have sum := h.summable.norm
  have value (s) : ∏ i ∈ s, (1 - x^(d i))⁻¹ = ∑' n, r s n := by
    have h₁ : Evaluates x (T s) (∑' n, r s n) :=
      (sum.of_norm_bounded (bound s)).hasSum
    have h₂ (i) : Evaluates x (f i) (1 - x^(d i)) := by
      have t := polynomial (x := x) (1 - Polynomial.X^d i)
      rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X,
        Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X] at t
      exact t
    have := h₁.mul (prod (s := s) (fun i _ => h₂ i))
    have e : T s * ∏ i ∈ s, f i = 1 := by
      unfold T
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one (fun i _ => PowerSeries.inv_mul_cancel _ (by simp [f,(hd i).ne']))
    rw [e] at this
    rw [Finset.prod_inv_distrib]
    exact (eq_inv_of_mul_eq_one_left (this.unique one)).symm
  show Tendsto (fun s => ∏ i ∈ s, (1 - x^(d i))⁻¹) atTop (nhds y)
  rw [funext value, ← h.tsum_eq]
  refine tendsto_tsum_of_dominated_convergence sum (fun n => ?_) (Eventually.of_forall bound)
  exact tendsto_const_nhds.congr' ((c n).mono fun s hs => congrArg (· * _) hs.symm)

end Evaluates
end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
