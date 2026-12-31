module

public import Mathlib.Analysis.Normed.Ring.Ultra

/-!
# Power-multiplicative norms and rings of integers

`unitBall R` is the closed unit ball subring in an ultrametric normed ring. The
orthogonal class `NormPowClass` says the norm respects all powers (including zeroth).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

/-- The norm respects all powers, including zeroth. -/
class NormPowClass (R : Type*) [Norm R] [Pow R ℕ] : Prop where
  norm_pow_eq (x : R) (n : ℕ) : ‖x ^ n‖ = ‖x‖ ^ n

export NormPowClass (norm_pow_eq)

instance (priority := low) {R : Type*} [SeminormedRing R] [NormOneClass R] [NormMulClass R] :
    NormPowClass R :=
  ⟨norm_pow⟩

instance {R S : Type*} [SeminormedRing R] [NormPowClass R] [SetLike S R] [SubringClass S R]
    (s : S) : NormPowClass s where
  norm_pow_eq x n := norm_pow_eq (x : R) n

variable (R : Type*) [SeminormedRing R] [NormOneClass R] [IsUltrametricDist R]

/-- The closed unit ball subring. -/
def unitBall : Subring R where
  carrier := { x | ‖x‖ ≤ 1 }
  zero_mem' := norm_zero.trans_le zero_le_one
  one_mem' := norm_one.le
  add_mem' hx hy := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
  mul_mem' hx hy := (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hx).trans hy)
  neg_mem' hx := (norm_neg _).trans_le hx

variable {R}

@[simp] lemma mem_unitBall (x : R) : x ∈ unitBall R ↔ ‖x‖ ≤ 1 := Iff.rfl

namespace unitBall

lemma norm_le_one (x : unitBall R) : ‖x‖ ≤ 1 := x.2

lemma isClosed : IsClosed (unitBall R : Set R) :=
  isClosed_le continuous_norm continuous_const

instance [CompleteSpace R] : CompleteSpace (unitBall R) := isClosed.completeSpace_coe

end unitBall
end OAI.NumberTheory.Langlands
