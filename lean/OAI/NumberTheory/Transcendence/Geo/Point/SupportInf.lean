module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic

/-! Support of finite intersection. -/

public section

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme} {ι : Type*}

lemma support_inf (I J : X.IdealSheafData) : (I ⊓ J).support = I.support ⊔ J.support := by
  refine le_antisymm ?_ (sup_le (support_antitone inf_le_left) (support_antitone inf_le_right))
  rw [← support_mul]
  apply support_antitone
  exact le_inf (fun U => Ideal.mul_le_left) (fun U => Ideal.mul_le_right)

lemma mem_support_iInf [Finite ι] (I : ι → X.IdealSheafData) (x : X) :
    x ∈ (iInf I).support ↔ ∃ i, x ∈ (I i).support := by
  classical
  cases nonempty_fintype ι
  suffices ∀ t : Finset ι, x ∈ (t.inf I).support ↔ ∃ i ∈ t, x ∈ (I i).support by
    simpa [Finset.inf_eq_iInf] using this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simp [support_top]; exact id
  | insert i t _ ih =>
      rw [Finset.inf_insert, support_inf]
      change x ∈ (I i).support ∨ x ∈ (t.inf I).support ↔ _
      simp [ih]

end AlgebraicGeometry.Scheme.IdealSheafData
