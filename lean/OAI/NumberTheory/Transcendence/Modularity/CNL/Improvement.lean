module

public import OAI.NumberTheory.Transcendence.Modularity.CNL.Symbol
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# An elementary improvement lemma

In a regular local ring take an ideal `J` and an element `b ∈ J` of order `s`.
If `J² ⊆ bJ` to depth `2s + (s+1)k`, then `J ⊆ (b)` to depth `s+k`. This weak
approximate normality statement (think of `J/b` as a finite algebra) will be
the key to a volume estimate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.CNL

namespace Orders
open MvPolynomial IsLocalRing

section

variable {σ K : Type*} [Field K]

variable {P Q : MvPolynomial σ K} {s : ℕ}

lemma unit_of_pow_dvd (hP : P ≠ 0) (hs : P.totalDegree < s)
    (h : Q ^ s ∣ P) : IsUnit Q := by
  induction s generalizing P with
  | zero => omega
  | succ s ih =>
    obtain ⟨R, rfl⟩ := h
    rw [pow_succ', mul_assoc] at hP hs
    obtain ⟨hQ, hP⟩ := mul_ne_zero_iff.mp hP
    rw [totalDegree_mul_of_isDomain hQ hP] at hs
    by_cases he : Q.totalDegree = 0
    · rw [totalDegree_eq_zero_iff_eq_C] at he
      rw [he] at hQ ⊢
      exact (isUnit_iff_ne_zero.mpr (ne_zero_of_map hQ)).map _
    exact ih hP (by omega) (dvd_mul_right ..)

lemma dvd_of_pow_dvd (hP : P ≠ 0) (hs : P.totalDegree ≤ s)
    (h : P ^ s ∣ Q ^ (s+1)) : P ∣ Q := by
  obtain ⟨p, q, r, hpq, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors P hP Q
  rw [mul_pow, mul_pow, pow_succ r, mul_assoc,
    mul_dvd_mul_iff_left (pow_ne_zero _ (mul_ne_zero_iff.mp hP).1)] at h
  have hdvd := hpq.pow.dvd_of_dvd_mul_right h
  have u : IsUnit p := unit_of_pow_dvd hP (Nat.lt_succ_of_le hs)
    (by rw [pow_succ]; exact mul_dvd_mul_right hdvd _)
  exact mul_dvd_mul_left _ u.dvd

attribute [local instance] MvPolynomial.gradedAlgebra in
lemma dvd_homogeneous {i : ℕ} (hP : P.IsHomogeneous s) (hQ : Q.IsHomogeneous (s+i)) (h : P ∣ Q) :
    ∃ R : MvPolynomial σ K, R.IsHomogeneous i ∧ Q = P * R := by
  obtain ⟨R, rfl⟩ := h
  let R' := DirectSum.decompose (homogeneousSubmodule σ K) R i
  exact ⟨R', R'.2, (DirectSum.decompose_of_mem_same (homogeneousSubmodule σ K) hQ).symm.trans
    (DirectSum.coe_decompose_mul_add_of_left_mem _ hP)⟩

end

variable {A : Type*} [CommRing A] [IsRegularLocalRing A]

lemma lift_homogeneous {σ : Type*} {n : ℕ} {R : MvPolynomial σ (ResidueField A)}
    (hR : R.IsHomogeneous n) :
    ∃ P : MvPolynomial σ A, P.IsHomogeneous n ∧ map (residue A) P = R := by
  obtain ⟨P, rfl⟩ := map_surjective _ residue_surjective R
  refine ⟨_, homogeneousComponent_isHomogeneous n P, Eq.trans ?_ (homogeneousComponent_eq_self hR)⟩
  ext d
  simp only [coeff_homogeneousComponent, coeff_map]
  split <;> simp

local notation "𝔪" => maximalIdeal A
variable {b a : A} {s k : ℕ}

/-- A one-digit improvement step. -/
lemma digit (hb : HasOrder b s) (ha : a ∈ 𝔪 ^ (s+k)) {c : A}
    (h : a ^ (s+1) - b ^ s * c ∈ 𝔪 ^ ((s+k)*(s+1)+1)) :
    ∃ z, a - b * z ∈ 𝔪 ^ (s+k+1) := by
  have e : (s+k)*(s+1) = s*s + (s + k*(s+1)) := by ring
  have hc : c ∈ 𝔪 ^ (s + k*(s+1)) := by
    apply (hb.pow s).cancel
    rw [← e, ← sub_sub_cancel (a ^ (s+1)) (b ^ s * c)]
    refine sub_mem ?_ (Ideal.pow_le_pow_right (Nat.le_succ _) h)
    rw [pow_mul]
    exact Ideal.pow_mem_pow ha _
  obtain ⟨x, hx⟩ := params A
  obtain ⟨P, hP, rfl⟩ := (mem_iff hx).mp hb.mem
  obtain ⟨Q, hQ, rfl⟩ := (mem_iff hx).mp ha
  obtain ⟨R, hR, rfl⟩ := (mem_iff hx).mp hc
  rw [← map_pow, ← map_pow, ← map_mul, ← map_sub] at h
  have he := symbol_zero hx
    ((hQ.pow (s+1)).sub (e.symm ▸ (hP.pow s).mul hR)) h
  rw [map_sub, sub_eq_zero, map_mul, map_pow, map_pow] at he
  have hdvd := dvd_of_pow_dvd (mt (symbol_zero_iff hx hP).mp hb.not_mem)
    (hP.map _).totalDegree_le ⟨_, he⟩
  obtain ⟨S, hS, eS⟩ := dvd_homogeneous (hP.map _) (hQ.map _) hdvd
  obtain ⟨Z, hZ, rfl⟩ := lift_homogeneous hS
  refine ⟨eval x Z, ?_⟩
  rw [← map_mul, ← map_sub, ← symbol_zero_iff hx (hQ.sub (hP.mul hZ)), map_sub,
    map_mul, eS, sub_self]

/-- Approximate finite-algebra condition, with `n` digits of precision
(after scaling by `b²`). -/
structure Approx (J : Ideal A) (b : A) (s n : ℕ) : Prop where
  ord : HasOrder b s
  mem : b ∈ J
  mul_le : J * J ≤ Ideal.span {b} * J ⊔ 𝔪 ^ (s+s+n)

namespace Approx

variable {J : Ideal A} {n : ℕ} (h : Approx J b s n)
include h

lemma pair {c : A} (ha : a ∈ J) (hc : c ∈ J) :
    ∃ d ∈ J, a * c - b * d ∈ 𝔪 ^ (s+s+n) := by
  obtain ⟨x, hx, y, hy, e⟩ := Submodule.mem_sup.mp (h.mul_le (Ideal.mul_mem_mul ha hc))
  obtain ⟨d, hd, rfl⟩ := Ideal.mem_span_singleton_mul.mp hx
  exact ⟨d, hd, by simpa [← e] using hy⟩

lemma base : J ≤ 𝔪 ^ s := by
  suffices ∀ i ≤ s, J ≤ 𝔪 ^ i from this _ le_rfl
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    intro a ha
    by_contra he
    specialize ih (Nat.le_of_succ_le hi)
    have hoa : HasOrder a i := ⟨ih ha, he⟩
    apply (hoa.mul hoa).not_mem
    obtain ⟨d, hd, e⟩ := h.pair ha ha
    rw [← sub_add_cancel (a*a) (b*d)]
    exact add_mem (Ideal.pow_le_pow_right (by omega) e)
      (Ideal.pow_le_pow_right (by omega) (mul_pow_mem h.ord.mem (ih hd)))

lemma power (ha : a ∈ J) (i : ℕ) :
    ∃ c ∈ J, a ^ (i+1) - b ^ i * c ∈ 𝔪 ^ (s*(i+1)+n) := by
  induction i with
  | zero => exact ⟨a, ha, by simp⟩
  | succ i ih =>
    obtain ⟨c, hc, e⟩ := ih
    obtain ⟨d, hd, e'⟩ := h.pair hc ha
    refine ⟨d, hd, ?_⟩
    rw [show a ^ (i+1+1) - b ^ (i+1) * d =
      (a ^ (i+1) - b ^ i * c) * a + b ^ i * (c * a - b * d) by ring]
    apply add_mem
    · rw [show s*(i+1+1)+n = s*(i+1)+n+s by ring]
      exact mul_pow_mem e (h.base ha)
    · rw [show s*(i+1+1)+n = s*i+(s+s+n) by ring]
      exact mul_pow_mem (h.ord.pow _).mem e'

/-- The improvement lemma. -/
theorem improve (ha : a ∈ J) (hk : k*(s+1) ≤ n) :
    ∃ z, a - b * z ∈ 𝔪 ^ (s+k) := by
  induction k with
  | zero => exact ⟨0, by simpa using h.base ha⟩
  | succ k ih =>
    rw [Nat.succ_mul] at hk
    obtain ⟨z, hz⟩ := ih (by omega)
    obtain ⟨c, -, he⟩ := h.power (sub_mem ha (J.mul_mem_right z h.mem)) s
    obtain ⟨y, hy⟩ := digit h.ord hz (Ideal.pow_le_pow_right (by rw [add_mul]; omega) he)
    exact ⟨z+y, by rw [mul_add, ← sub_sub]; exact hy⟩

end Approx

end Orders

end OAI.NumberTheory.Transcendence.Modularity.CNL
