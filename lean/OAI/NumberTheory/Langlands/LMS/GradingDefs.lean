module

public import OAI.NumberTheory.Langlands.LMS.Defs

/-!
# Projections and restrictions
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LMS
variable {C : Ac} [Tensor C] [Rows C] {t : Bool} (S : LMS C t) {A B : Row C}

/-- Project to the first summand; the left adjoint to block sum, first component.
Specified in complete systems (and for scalar bounded inputs more generally). -/
noncomputable def proj (h : A.Same B) (z : S h.sum) : S A :=
  Classical.epsilon (IsLeast {x | ∃ y, z ≤ S.sum h x y})

/-- Restrict to the second summand; right adjoint to block sum, second component.
Specified in complete systems (and for scalar bounded inputs more generally). -/
noncomputable def rest (h : A.Same B) (z : S h.sum) : S B :=
  Classical.epsilon (IsGreatest {y | ∃ x, S.sum h x y ≤ z})

end OAI.NumberTheory.Langlands.LMS
