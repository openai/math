module

public import OAI.NumberTheory.ShaAV.PV.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# A crude dimension bound for forms
-/

namespace SAV.PV

open Module MvPolynomial

/-- The box bound in the ambient number of coordinates. -/
public lemma finrank_forms_le (X : PV) (d : ℕ) :
    finrank ℂ (X.forms d) ≤ (d + 1) ^ Fintype.card X.ι := by
  haveI : Infinite ℂ := Infinite.of_injective _ CharZero.cast_injective
  obtain ⟨t, ht⟩ := Infinite.exists_subset_card_eq ℂ (d + 1)
  let W := homogeneousSubmodule X.ι ℂ d
  let f : W →ₗ[ℂ] (X.ι → t) → ℂ := LinearMap.pi fun x =>
    (aeval (fun i => (x i).val)).toLinearMap.comp W.subtype
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr fun p hp => Subtype.ext ?_
    apply eq_zero_of_eval_zero_at_prod_finset p.val (fun _ => t)
    · intro i
      rw [ht, Nat.lt_succ_iff]
      exact (degreeOf_le_totalDegree _ _).trans (IsHomogeneous.totalDegree_le p.property)
    · intro x hx
      rw [← aeval_eq_eval]
      exact congrFun hp (fun i => ⟨x i, hx i⟩)
  haveI : Module.Finite ℂ W := Module.Finite.of_injective f hf
  refine (Submodule.finrank_map_le _ W).trans ?_
  exact (LinearMap.finrank_le_finrank_of_injective hf).trans (by simp [ht])

end SAV.PV
