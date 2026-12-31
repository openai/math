module

import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.Algebra.Polynomial.Splits
public import OAI.NumberTheory.Langlands.Newton
public import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Descent of polynomials and bounds from power sums
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Summit

open Extensions
open Finset Polynomial

variable {E : Type*} [Field E] (t : ℕ → E)

def ee (k : ℕ) : E :=
  if k = 0 then 1
  else (-1)^(k+1) * (∑ i : Fin k, (-1)^i.val * ee i.val * t (k-i.val)) / k
termination_by k

variable (σ : E →+* ℂ)

lemma ee_eq (s : Multiset ℂ) (ht : ∀ j, 0 < j → σ (t j) = s.powerSum j) (k : ℕ) :
    σ (ee t k) = s.esymm k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
  rw [ee]
  split
  next h => simp [h]
  next h =>
    simp only [map_div₀, map_mul, map_pow, map_neg, map_one, map_sum, map_natCast]
    rw [div_eq_iff (by exact_mod_cast h), mul_comm _ (k : ℂ), Multiset.mul_esymm_eq_sum]
    congr 1
    refine sum_bij' (fun i _ => (i.val,k-i.val))
      (fun a h => ⟨a.1,(mem_filter.mp h).2⟩) ?_ (by simp) (by simp) ?_ ?_
    · intro i _; simp [Nat.add_sub_of_le i.isLt.le]
    · rintro ⟨i,j⟩ hm
      obtain rfl : i+j=k := mem_antidiagonal.mp (mem_filter.mp hm).1
      simp
    · intro i _
      rw [ih i i.isLt, ht _ (by omega)]

variable {R : ℝ} {d : ℕ}

lemma ee_le (hr : 1 ≤ R) (ht : ∀ j, 0 < j → j ≤ d → ‖σ (t j)‖ ≤ R)
    {k : ℕ} (le : k ≤ d) : ‖σ (ee t k)‖ ≤ R^k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
  rw [ee]
  split
  next h => simp [h]
  next h =>
    simp only [map_div₀, map_mul, map_pow, map_neg, map_one, map_sum, map_natCast,
      norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast]
    rw [div_le_iff₀ (by positivity)]
    refine (norm_sum_le_of_le _ (n := fun _ => R^k) ?_).trans_eq (by simp [mul_comm])
    intro i _
    rw [norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    refine (mul_le_mul (ih i i.isLt (by omega)) (ht _ (by omega) (by omega))
      (norm_nonneg _) (pow_nonneg (by linarith) _)).trans ?_
    rw [← pow_succ]
    exact pow_le_pow_right₀ hr i.isLt

def poly (d : ℕ) : E[X] :=
  ∑ i ∈ Finset.range (d+1), monomial i ((-1)^(d-i) * ee t (d-i))

lemma coeff_poly (i : ℕ) :
    (poly t d).coeff i = if i ≤ d then (-1)^(d-i) * ee t (d-i) else 0 := by
  simp [poly, coeff_monomial]

lemma eq_poly (p : ℂ[X]) (hp : p.Splits) (m : p.Monic) (hd : p.natDegree = d)
    (ht : ∀ j, 0 < j → σ (t j) = p.roots.powerSum j) :
    p = (poly t d).map σ := by
  subst d
  ext i
  rw [coeff_map, coeff_poly]
  split
  next h => rw [coeff_eq_esymm_roots_of_splits hp h, m.leadingCoeff, one_mul,
    map_mul,map_pow,map_neg,map_one,ee_eq t σ _ ht]
  next h => rw [coeff_eq_zero_of_natDegree_lt (not_le.mp h), map_zero]

lemma poly_le (hr : 1 ≤ R) (ht : ∀ j, 0 < j → j ≤ d → ‖σ (t j)‖ ≤ R)
    (i : ℕ) : ‖σ ((poly t d).coeff i)‖ ≤ R^d := by
  rw [coeff_poly]
  split
  · rw [map_mul,map_pow,map_neg,map_one,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    exact (ee_le t σ hr ht (Nat.sub_le ..)).trans (pow_le_pow_right₀ hr (Nat.sub_le ..))
  · rw [map_zero,norm_zero]; exact pow_nonneg (by linarith) _

lemma integral_esymm (s : Multiset ℂ) (h : ∀ z ∈ s, IsIntegral ℤ z)
    (k : ℕ) : IsIntegral ℤ (s.esymm k) := by
  induction s using Multiset.induction_on generalizing k with
  | empty =>
    cases k
    · rw [Multiset.esymm_zero]; exact isIntegral_one
    · rw [Multiset.esymm_of_card_lt _ (by simp)]
      exact isIntegral_zero
  | cons x s ih =>
    cases k
    · rw [Multiset.esymm_zero]; exact isIntegral_one
    simp only [Multiset.mem_cons, forall_eq_or_imp] at h
    rw [Multiset.esymm_cons_succ]
    exact (ih h.2 _).add (h.1.mul (ih h.2 _))

lemma descend {x : E} (h : IsIntegral ℤ (σ x)) : IsIntegral ℤ x :=
  (isIntegral_algHom_iff σ.toIntAlgHom (RingHom.injective σ)).mp h

lemma integral (s : Multiset ℂ) (ht : ∀ j, 0 < j → σ (t j) = s.powerSum j)
    (h : ∀ z ∈ s, IsIntegral ℤ z) (d : ℕ) :
    IsIntegral ℤ (t 1) ∧ ∀ i, IsIntegral ℤ ((poly t d).coeff i) := by
  constructor
  · apply descend σ
    rw [ht _ Nat.zero_lt_one, Multiset.powerSum_one, ← Multiset.esymm_one]
    exact integral_esymm s h _
  · intro i
    rw [coeff_poly]
    split
    · apply descend σ
      rw [map_mul,map_pow,map_neg,map_one,ee_eq t σ _ ht]
      exact (isIntegral_one.neg.pow _).mul (integral_esymm s h _)
    · exact isIntegral_zero

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Summit
