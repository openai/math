module

public import OAI.NumberTheory.Langlands.LatticeModifications.Two.Mixed
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Mixed degree recursion

Use rotation through the last index. There too the difference is
independent of u (take missing minus degree zero). Thus all deleted
products are determined by a common polynomial vanishing at each q^(-u).
Avoids needing separate q-binomial computation.
-/

@[expose] public section
noncomputable section
open Polynomial Finset
namespace OAI.NumberTheory.Langlands.LatticeModifications.Two

variable (k : Type) [Field k] (q n : ℕ) [Power k q]

structure Numbers : Prop where
  initial (u : ℕ) (hu : u < n) : dminus k q n 0 u = 1
  last (u : ℕ) (hu : u < n) : dplus k q n n u = (-1)^(n-1)
  difference {i u : ℕ} (hi : 0 < i) (hi' : i < n) (hu : u < n) :
    dplus k q n i u - dminus k q n i u = (-1)^(i-1) * (N k q n i : ℝ)
  rotate {i u : ℕ} (hi : i < n) (hu : u < n) :
    (q : ℝ)^i * dplus k q n (i+1) u = (q : ℝ)^u * dminus k q n i u

namespace Numbers

def D (u i : ℕ) : ℝ := (q : ℝ)^(i.choose 2) * dminus k q n i u

def P (u : ℕ) : ℝ[X] := ∑ i ∈ range n, monomial i (D k q n u i)

def Q (u : ℕ) : ℝ[X] :=
  (1 - C ((q : ℝ)^u) * X) * P k q n u

variable {k q n} {u v i : ℕ} (h : Numbers k q n)

lemma coeff_P : (P k q n u).coeff i = if i < n then D k q n u i else 0 := by
  simp [P, finsetSum_coeff, coeff_monomial]

lemma coeff_Q :
    (Q k q n u).coeff (i+1) =
      (if i+1 < n then D k q n u (i+1) else 0) -
      (q : ℝ)^u * (if i < n then D k q n u i else 0) := by
  rw [Q, sub_mul, one_mul, mul_assoc, coeff_sub, coeff_C_mul, coeff_X_mul,
    coeff_P, coeff_P]

lemma degree_Q : (Q k q n u).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.mpr ?_
  rintro (_|i) hi
  · omega
  rw [coeff_Q, ite_eq_right (by omega), ite_eq_right (by omega), mul_zero, sub_self]

include h

lemma zero_Q (hu : u < n) : (Q k q n u).coeff 0 = 1 := by
  simp [Q, coeff_P, Nat.zero_lt_of_lt hu, D, h.initial _ hu]

lemma rot (hu : u < n) (hi : i < n) :
    (q : ℝ)^u * D k q n u i =
      (q : ℝ)^((i+1).choose 2) * dplus k q n (i+1) u := by
  have : (i+1).choose 2 = i.choose 2 + i := by
    rw [Nat.choose, Nat.choose_one_right, add_comm]
  rw [D, this, pow_add, mul_assoc, h.rotate hi hu]
  ring

lemma same_Q (hu : u < n) (hv : v < n) : Q k q n u = Q k q n v := by
  apply Polynomial.ext
  rintro (_|i)
  · rw [h.zero_Q hu, h.zero_Q hv]
  rw [coeff_Q, coeff_Q]
  by_cases hi : i < n
  · rw [ite_eq_left hi, ite_eq_left hi, h.rot hu hi, h.rot hv hi]
    by_cases h' : i+1 < n
    · rw [ite_eq_left h', ite_eq_left h', D, D, ← mul_sub, ← mul_sub, ← neg_sub,
        h.difference (by omega) h' hu, ← h.difference (by omega) h' hv, neg_sub]
    · rw [ite_eq_right h', ite_eq_right h', show i+1 = n by omega, h.last _ hu, h.last _ hv]
  · have e : ¬i+1 < n := by omega
    simp [hi, e]

omit h in
lemma factors_erase (hu : u < n) :
    factors q (range n) =
      (1 - C ((q : ℝ)^u) * X) * factors q ((range n).erase u) := by
  rw [factors, factors, map_pow, map_natCast]
  exact (mul_prod_erase _ _ (mem_range.mpr hu)).symm

omit h in
lemma degree_factors : (factors q (range n)).natDegree ≤ n := by
  refine (natDegree_prod_le ..).trans ?_
  apply le_trans (sum_le_sum (g := fun _ => 1) ?_) (by simp)
  intro i _
  rw [← map_natCast (C (R := ℝ)), ← map_pow]
  refine (natDegree_sub_le ..).trans (max_le (by simp) ?_)
  exact natDegree_mul_le.trans (by simp)

lemma Q_eq (hu : u < n) : Q k q n u = factors q (range n) := by
  classical
  have hq : 1 < (q : ℝ) := by exact_mod_cast Power.one_lt k q
  let f (i : ℕ) := ((q : ℝ)^i)⁻¹
  have inj : Function.Injective f :=
    fun _ _ e => (pow_right_strictMono₀ hq).injective (inv_injective e)
  have pq : 0 < (q : ℝ) := zero_lt_one.trans hq
  have hn (i : ℕ) : f i ≠ 0 := by unfold f; positivity
  apply eq_of_natDegree_lt_card_of_eval_eq' _ _ (insert 0 ((range n).image f))
  · intro x hx
    obtain rfl | hx := mem_insert.mp hx
    · rw [← coeff_zero_eq_eval_zero, h.zero_Q hu]
      simp [factors, eval_prod]
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [h.same_Q hu (mem_range.mp hi), factors_erase (mem_range.mp hi), Q]
    simp only [eval_mul, eval_sub, eval_one, eval_C, eval_X, f,
      mul_inv_cancel₀ (pow_ne_zero i pq.ne'), sub_self, zero_mul]
  · rw [card_insert_of_notMem (by simp [hn]), card_image_of_injective _ inj, card_range]
    exact Nat.lt_succ_of_le (max_le degree_Q degree_factors)

lemma coefficient (hi : i < n) (hu : u < n) :
    (q : ℝ) ^ (i.choose 2) * dminus k q n i u =
      (factors q ((range n).erase u)).coeff i := by
  have e := h.Q_eq hu
  rw [Q, factors_erase hu] at e
  have nz : 1 - C ((q : ℝ)^u) * X ≠ 0 := by
    intro z
    apply one_ne_zero (α := ℝ)
    simpa using congrArg (eval 0) z
  rw [← mul_left_cancel₀ nz e, coeff_P, ite_eq_left hi, D]

end Numbers
end OAI.NumberTheory.Langlands.LatticeModifications.Two

namespace OAI.NumberTheory.Langlands.LatticeModifications.Two

variable (k : Type) [Field k] (q n : ℕ) [Power k q]

/-- Full degree result, including the index endpoints and local
change per rational subspace. -/
structure Result : Prop where
  main : Mixed k q n
  all_indices : Numbers k q n
  change (i : ℕ) (hi : i+1 < n) : Change.Certificate k q n i

/-- Target proposition for two:degrees. -/
def Goal : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (q n : ℕ) [Power k q], 2 ≤ n → Result k q n

end OAI.NumberTheory.Langlands.LatticeModifications.Two
