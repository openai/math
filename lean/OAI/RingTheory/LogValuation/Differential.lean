module

public import OAI.RingTheory.Frobenius.Jacobian
public import OAI.RingTheory.LogValuation.OrthogonalPMonomials
import Mathlib.Algebra.BigOperators.WithTop

/-!
# Logarithmic valuations of determinants and partial derivatives

Entrywise bounds by sums of row and column weights give a determinant bound.
For an orthogonal p-basis, the Euler derivative in any coordinate does not
increase the logarithmic value.
-/

open OAI.RingTheory OAI.RingTheory.Frobenius

@[expose] public section

noncomputable section

namespace OAI.RingTheory.LogValuation

open Finset

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharP K p]
  {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → K}

section
variable {R : Type*} [CommRing R] (v : LogValuation R Γ)

lemma natCast_nonpos (n : ℕ) : v n ≤ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact v.map_add_le ih v.map_one.le

lemma intCast_nonpos (n : ℤ) : v n ≤ 0 := by
  cases n with
  | ofNat n => simpa using natCast_nonpos v n
  | negSucc n =>
    change v (↑(-(↑(n + 1) : ℤ))) ≤ 0
    rw [Int.cast_neg, Int.cast_natCast, v.map_neg]
    exact natCast_nonpos v (n + 1)

/-- Determinant bound for additive row and column weights. -/
lemma det_le {M : Matrix ι ι R} {r c : ι → Γ}
    (h : ∀ i j, v (M i j) ≤ ↑(r i + c j)) :
    v M.det ≤ ↑((∑ i, r i) + (∑ j, c j)) := by
  rw [Matrix.det_apply']
  apply v.map_sum_le
  intro σ _
  rw [v.map_mul, v.map_prod, ← Equiv.sum_comp σ r, ← sum_add_distrib, WithBot.coe_sum]
  exact (add_le_of_nonpos_left (intCast_nonpos v _)).trans (sum_le_sum fun _ _ ↦ h _ _)
end

variable {v : LogValuation K Γ}

omit [DecidableEq ι] in
/-- Multiplying the partial derivative by its coordinate does not increase the value. -/
lemma OrthogonalPMonomials.partialDerivative_le (h : v.OrthogonalPMonomials p x)
    (hx : IsPBasis p x) (i) (f) :
    v (hx.partialDerivative i f) + v (x i) ≤ v f := by
  classical
  rw [add_comm, ← v.map_mul]
  conv_lhs => rw [← hx.pSum_coeff f, pSum_eq, map_sum, mul_sum]
  apply v.map_sum_le
  intro e _
  rw [AbsoluteDerivation.leibniz, AbsoluteDerivation.apply_pow_charP_eq_zero, zero_mul,
    add_zero, RingHom.id_apply, mul_left_comm,
    euler_pMonomial _ _ _ (hx.partialDerivative_x i), mul_left_comm, v.map_mul]
  exact (add_le_of_nonpos_left (natCast_nonpos v _)).trans (h.coeff hx f e)

end OAI.RingTheory.LogValuation
