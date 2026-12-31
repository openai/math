module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import OAI.NumberTheory.Langlands.RootsBasic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Ghost calculus of local factors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse


open PowerSeries

namespace EulerFactor

/-- Log derivative has nth moment a(n), n>0.
Concretely the coefficient of X^(n-1) in f'/f. -/
structure Ghost (f : PowerSeries ℂ) (a : ℕ → ℂ) : Prop where
  constant : constantCoeff f = 1
  diff : derivative f = f * mk (fun n => a (n+1))


namespace Ghost

open Extensions

variable {f g : PowerSeries ℂ} {a b : ℕ → ℂ}

lemma one : Ghost 1 (fun _ => 0) := by
  refine ⟨map_one _, ?_⟩
  ext n
  simp [coeff_mk]

lemma mul (hf : Ghost f a) (hg : Ghost g b) :
    Ghost (f*g) (fun n => a n + b n) := by
  refine ⟨by rw [map_mul, hf.constant, hg.constant, mul_one], ?_⟩
  have e : PowerSeries.mk (fun n => a (n+1) + b (n+1)) =
      PowerSeries.mk (fun n => a (n+1)) + PowerSeries.mk (fun n => b (n+1)) := by
    ext n
    rw [map_add, coeff_mk, coeff_mk, coeff_mk]
  rw [Derivation.leibniz, hf.diff, hg.diff, e, smul_eq_mul, smul_eq_mul]
  ring

lemma inv (hf : Ghost f a) : Ghost (f⁻¹) (fun n => -a n) := by
  refine ⟨by erw [PowerSeries.constantCoeff_inv, hf.constant, inv_one], ?_⟩
  have e : PowerSeries.mk (fun n => -a (n+1)) = -PowerSeries.mk (fun n => a (n+1)) := by
    ext n
    rw [map_neg, coeff_mk, coeff_mk]
  rw [derivative_inv', hf.diff, e, neg_mul, pow_two, mul_assoc, ← mul_assoc f⁻¹ f,
    PowerSeries.inv_mul_cancel _ (by rw [hf.constant]; exact one_ne_zero), one_mul, mul_neg]

lemma prod {ι : Type*} {f : ι → PowerSeries ℂ} {a : ι → ℕ → ℂ}
    (h : ∀ i, Ghost (f i) (a i)) (S : Finset ι) :
    Ghost (∏ i ∈ S, f i) (fun n => ∑ i ∈ S, a i n) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty, Finset.sum_empty] using one
  | @insert i S hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i).mul ih

lemma coeff_eq (hf : Ghost f a) (hg : Ghost g b) (n : ℕ)
    (h : ∀ i, 0 < i → i ≤ n → a i = b i) : coeff n f = coeff n g := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa using hf.constant.trans hg.constant.symm
    | succ n =>
      apply mul_right_cancel₀ (show (n:ℂ)+1 ≠ 0 by
        exact_mod_cast (Nat.succ_ne_zero n))
      rw [← coeff_derivative, ← coeff_derivative, hf.diff, hg.diff, coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl ?_
      rintro ⟨i,j⟩ hij
      have : i + j = n := Finset.mem_antidiagonal.mp hij
      dsimp only
      rw [coeff_mk, coeff_mk, h _ (by omega) (by omega),
        ih i (by omega) (fun a ha le => h a ha (by omega))]

lemma binomial (z : ℂ) {d : ℕ} (hd : 0 < d) :
    Ghost (1 - C z * X ^ d) (fun n => if d ∣ n then -(d:ℂ) * z^(n/d) else 0) := by
  refine ⟨by simp [hd.ne'], ?_⟩
  ext n
  rw [coeff_derivative, map_sub, coeff_one, coeff_C_mul, coeff_X_pow, sub_mul (1 : PowerSeries ℂ), one_mul,
    map_sub, mul_assoc (C z), coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_mk]

  rw [ite_eq_right (Nat.succ_ne_zero _)]
  rcases lt_trichotomy (n+1) d with h|h|h
  · have : ¬ d ∣ n+1 := fun hn => h.not_ge (Nat.le_of_dvd (Nat.succ_pos _) hn)
    simp [this,h.ne,show ¬ d ≤ n by omega]
  · subst d
    simp
    ring
  · rw [ite_eq_right h.ne', ite_eq_left (show d ≤ n by omega),
      show n+1=n-d+1+d from by omega]
    simp only [Nat.dvd_add_self_right, Nat.add_div_right _ hd]
    split
    · rw [pow_succ]; ring
    · ring

lemma factors (s : Multiset ℂ) {d : ℕ} (hd : 0 < d) :
    Ghost ((((s.map (fun z => 1 - Polynomial.C z * Polynomial.X)).prod).comp
      (Polynomial.X ^ d) : Polynomial ℂ) : PowerSeries ℂ)
      (fun n => if d ∣ n then -(d:ℂ) * s.powerSum (n/d) else 0) := by
  induction s using Multiset.induction with
  | empty => simpa [Multiset.powerSum] using one
  | @cons z s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.mul_comp,
      Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.X_comp]
    simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
    convert (binomial z hd).mul ih using 1
    funext n
    simp [Multiset.powerSum, mul_add]
    split <;> simp


variable {G : Type*} [Group G]

lemma factor (U : FRep ℂ G) (g : G) {d : ℕ} (hd : 0 < d) :
    Ghost (((U.euler g).comp (Polynomial.X ^ d)) : PowerSeries ℂ)
      (fun n => if d ∣ n then -(d:ℂ) * U.char (g ^ (n/d)) else 0) := by
  rw [U.euler_eq]
  simpa only [U.powerSum_roots] using factors (U.roots g) hd

lemma euler (U : FRep ℂ G) (g : G) :
    Ghost (U.euler g : PowerSeries ℂ) (fun n => -U.char (g ^ n)) := by
  simpa using factor U g Nat.zero_lt_one

end Ghost
end EulerFactor
end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
