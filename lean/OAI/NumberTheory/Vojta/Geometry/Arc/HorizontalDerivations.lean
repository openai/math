module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Derivation.Basic
import OAI.NumberTheory.Transcendence.Shared.FieldDerivation

/-!
# Horizontal derivations on rational functions

Integrality at ordinary points, logarithmic integrality at infinity,
and specialization.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Arc
open Polynomial
open scoped RatFunc

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

local notation "ι" => algebraMap K[X] K⟮X⟯

/-- Specializes at zero. -/
@[expose]
def SpecZero (z : K⟮X⟯) (a : K) : Prop :=
  ∃ p q : K[X], q.eval 0 = 1 ∧ p.eval 0 = a ∧ z * ι q = ι p

namespace SpecZero

variable {x y : K⟮X⟯} {a b : K}

lemma poly (p : K[X]) : SpecZero (ι p) (p.eval 0) :=
  ⟨p, 1, eval_one, rfl, by rw [map_one, mul_one]⟩

lemma const (a : K) : SpecZero (algebraMap K K⟮X⟯ a) a := by
  simpa only [RatFunc.algebraMap_eq_C, RatFunc.algebraMap_C, eval_C] using poly (C a)

lemma zero : SpecZero (0 : K⟮X⟯) 0 := by simpa using const (0 : K)

lemma one : SpecZero (1 : K⟮X⟯) 1 := by simpa using const (1 : K)

lemma add (h : SpecZero x a) (h' : SpecZero y b) : SpecZero (x + y) (a + b) := by
  obtain ⟨p, q, hq, rfl, hp⟩ := h
  obtain ⟨r, s, hs, rfl, hr⟩ := h'
  refine ⟨p * s + r * q, q * s, by simp [hq, hs], by simp [hq, hs], ?_⟩
  rw [map_add, map_mul, map_mul, map_mul, ← hp, ← hr]
  ring

lemma mul (h : SpecZero x a) (h' : SpecZero y b) : SpecZero (x * y) (a * b) := by
  obtain ⟨p, q, hq, rfl, hp⟩ := h
  obtain ⟨r, s, hs, rfl, hr⟩ := h'
  exact ⟨p * r, q * s, by simp [hq, hs], eval_mul, by rw [map_mul, map_mul, ← hp, ← hr]; ring⟩

lemma sum {I : Type*} {s : Finset I} {f : I → K⟮X⟯} {g : I → K}
    (h : ∀ i, SpecZero (f i) (g i)) :
    SpecZero (∑ i ∈ s, f i) (∑ i ∈ s, g i) :=
  Finset.sum_hom_rel zero (fun i _ _ => (h i).add)

lemma prod {I : Type*} {s : Finset I} {f : I → K⟮X⟯} {g : I → K}
    (h : ∀ i, SpecZero (f i) (g i)) :
    SpecZero (∏ i ∈ s, f i) (∏ i ∈ s, g i) :=
  Finset.prod_hom_rel one (fun i _ _ => (h i).mul)

lemma ne_zero (h : SpecZero x a) (ha : a ≠ 0) : x ≠ 0 := by
  obtain ⟨p, q, -, rfl, hp⟩ := h
  rintro rfl
  have e : p = 0 := RatFunc.algebraMap_injective K (by rw [← hp, zero_mul, map_zero])
  exact ha (by rw [e, eval_zero])

lemma neg (h : SpecZero x a) : SpecZero (-x) (-a) := by
  simpa using (const (-1 : K)).mul h

lemma inv (h : SpecZero x a) (ha : a ≠ 0) : SpecZero x⁻¹ a⁻¹ := by
  have hx := h.ne_zero ha
  obtain ⟨p, q, hq, hp, he⟩ := h
  refine ⟨q * C a⁻¹, p * C a⁻¹, by simp [hp, ha], by simp [hq], ?_⟩
  rw [map_mul, map_mul, ← he, mul_assoc x, inv_mul_cancel_left₀ hx]

lemma div (h : SpecZero x a) (h' : SpecZero y b) (hb : b ≠ 0) :
    SpecZero (x / y) (a / b) := by
  simpa only [div_eq_mul_inv] using h.mul (h'.inv hb)

end SpecZero

/-- Coefficientwise extension of a derivation to rational functions. -/
structure Horizontal (d : Derivation k K K) (D : Derivation k K⟮X⟯ K⟮X⟯) : Prop where
  const (a : K) : D (algebraMap K K⟮X⟯ a) = algebraMap K K⟮X⟯ (d a)
  var : D RatFunc.X = 0

lemma exists_horizontal [CharZero K] (d : Derivation k K K) : ∃ D, Horizontal d D := by
  have hx : AlgebraicIndependent K (fun _ : Unit => (RatFunc.X : K⟮X⟯)) :=
    algebraicIndependent_unique_type_iff.mpr RatFunc.transcendental_X
  obtain ⟨D, h, h'⟩ := OAI.NumberTheory.Transcendence.FieldDerivation.extend_derivation hx d (fun _ => 0)
  exact ⟨D, h, h' ()⟩

lemma exists_deriv_extend {F : Type*} [Field F] [Algebra k F]
    (K : Type*) [Field K] [CharZero K] [Algebra k K] [Algebra F K] [IsScalarTower k F K]
    (d : Derivation k F F) :
    ∃ D : Derivation k K K, ∀ a : F, D (algebraMap F K a) = algebraMap F K (d a) := by
  have hx : AlgebraicIndependent F (fun _ : Empty => (0 : K)) := algebraicIndependent_empty_type
  obtain ⟨D, h, -⟩ := OAI.NumberTheory.Transcendence.FieldDerivation.extend_derivation hx d (fun _ => 0)
  exact ⟨D, h⟩

namespace Horizontal

variable {d : Derivation k K K} {D : Derivation k K⟮X⟯ K⟮X⟯} (h : Horizontal d D)
include h

lemma poly (p : K[X]) :
    ∃ p' : K[X], D (ι p) = ι p' ∧ p'.natDegree ≤ p.natDegree ∧
      p'.eval 0 = d (p.eval 0) := by
  obtain ⟨p', he, hc⟩ : ∃ p' : K[X], D (ι p) = ι p' ∧ ∀ i, p'.coeff i = d (p.coeff i) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨p', hp, hp'⟩ := hp
      obtain ⟨q', hq, hq'⟩ := hq
      exact ⟨p' + q', by rw [map_add, map_add, map_add, hp, hq],
        fun i => by rw [coeff_add, coeff_add, map_add, hp', hq']⟩
    | monomial n a =>
      refine ⟨monomial n (d a), ?_, fun i => ?_⟩
      · rw [RatFunc.algebraMap_monomial, RatFunc.algebraMap_monomial, D.leibniz,
          D.leibniz_pow, h.var, ← RatFunc.algebraMap_eq_C, h.const]
        simp [mul_comm]
      · rw [coeff_monomial, coeff_monomial]
        split <;> simp
  refine ⟨p', he, natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => ?_), ?_⟩
  · rw [hc, coeff_eq_zero_of_natDegree_lt hi, map_zero]
  · simpa only [coeff_zero_eq_eval_zero] using hc 0

lemma spec_poly (p : K[X]) : SpecZero (D (ι p)) (d (p.eval 0)) := by
  obtain ⟨p', he, -, hc⟩ := h.poly p
  rw [he, ← hc]
  exact SpecZero.poly _

lemma specialize {z : K⟮X⟯} {a : K} (hz : SpecZero z a) :
    SpecZero (D z) (d a) := by
  obtain ⟨p, q, hq, rfl, he⟩ := hz
  have hq0 : q.eval 0 ≠ 0 := by rw [hq]; exact one_ne_zero
  have hs := ((h.spec_poly p).add ((show SpecZero z _ from ⟨p, q, hq, rfl, he⟩).mul
    (h.spec_poly q)).neg).div (SpecZero.poly q) hq0
  rw [← he, D.leibniz, smul_eq_mul, smul_eq_mul, add_comm, neg_add_cancel_left,
    mul_div_cancel_left₀ _ ((SpecZero.poly q).ne_zero hq0)] at hs
  simpa [hq] using hs

end Horizontal

variable (R : ValuationSubring K⟮X⟯) (hR : ∀ a : K, algebraMap K K⟮X⟯ a ∈ R)
include hR

private lemma trivialOn : R.valuation.IsTrivialOn K :=
  .of_le_one _ fun a => (R.valuation_le_one_iff _).mpr (hR a)

lemma poly_mem (ht : RatFunc.X ∈ R) (p : K[X]) : ι p ∈ R := by
  let := trivialOn R hR
  exact (R.valuation_le_one_iff _).mp
    (valuation_le_one_of_valuation_X_le_one K ((R.valuation_le_one_iff _).mpr ht) p)

namespace Horizontal

variable {d : Derivation k K K} {D : Derivation k K⟮X⟯ K⟮X⟯}

lemma finite (h : Horizontal d D) (ht : RatFunc.X ∈ R)
    {z : K⟮X⟯} (hz : z ∈ R) : D z ∈ R := by
  have pm := poly_mem R hR ht
  have hinv : (ι z.denom)⁻¹ ∈ R := by
    obtain ⟨a, b, he⟩ := z.isCoprime_num_denom
    have hn := (map_ne_zero_iff ι (RatFunc.algebraMap_injective K)).mpr z.denom_ne_zero
    rw [← one_div, ← map_one ι, ← he, map_add, map_mul, map_mul, add_div,
      mul_div_cancel_right₀ _ hn, mul_div_assoc, z.num_div_denom]
    exact add_mem (mul_mem (pm _) hz) (pm _)
  obtain ⟨_, hp, -⟩ := h.poly z.num
  obtain ⟨_, hq, -⟩ := h.poly z.denom
  rw [← z.num_div_denom, D.leibniz_div, hp, hq]
  exact mul_mem (pow_mem hinv _) (sub_mem (mul_mem (pm _) (pm _)) (mul_mem (pm _) (pm _)))

lemma infinity (h : Horizontal d D) (ht : RatFunc.X ∉ R)
    {z : K⟮X⟯} (hz : z ≠ 0) : D z / z ∈ R := by
  let := trivialOn R hR
  rw [← R.valuation_le_one_iff, not_le] at ht
  have aux (p : K[X]) (hp : p ≠ 0) : D (ι p) / ι p ∈ R := by
    obtain ⟨p', he, hd, -⟩ := h.poly p
    rw [he]
    by_cases hp' : p' = 0
    · rw [hp', map_zero, zero_div]; exact zero_mem _
    rw [← R.valuation_le_one_iff, map_div₀,
      ← RatFunc.coePolynomial_eq_algebraMap, ← RatFunc.coePolynomial_eq_algebraMap,
      valuation_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X K ht hp,
      valuation_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X K ht hp',
      div_le_one₀ (pow_pos (zero_lt_one.trans ht) _)]
    exact pow_le_pow_right₀ ht.le hd
  have h1 := RatFunc.num_ne_zero hz
  have h2 := z.denom_ne_zero
  convert sub_mem (aux z.num h1) (aux z.denom h2) using 1
  have hn := (map_ne_zero_iff ι (RatFunc.algebraMap_injective K)).mpr h1
  have hd := (map_ne_zero_iff ι (RatFunc.algebraMap_injective K)).mpr h2
  conv_lhs => rw [← z.num_div_denom, D.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

end Horizontal
end OAI.NumberTheory.Vojta.Geometry.Arc
