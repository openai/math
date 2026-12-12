module

public import OAI.NumberTheory.Transcendence.MixedTate.Dirichlet.ExamplesFieldSpec

public import OAI.NumberTheory.Transcendence.MixedTate.Dirichlet.ExamplesSpec
public import OAI.NumberTheory.Transcendence.MixedTate.Period
import OAI.NumberTheory.Transcendence.MixedTate.Dirichlet.TrivialIndex
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int

open Polynomial

namespace OAI.NumberTheory.Transcendence.MixedTate

open Arith

public theorem integerBound_of_quasi {z : ℂ} (ht : Transcendental ℤ z)
    (h : HasQuasiUnivariateMeasure z) : IntegerBound z := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun f hf => ?_⟩
  have hm : aeval z f ≠ 0 := fun he => ht ⟨f,hf,he⟩
  refine ⟨hm,?_⟩
  have le : 1 ≤ ⨆ i, ‖f.coeff i‖ := by
    have fin : (Set.range fun i => ‖f.coeff i‖).Finite :=
      (Set.range_comp norm f.coeff).symm ▸ (f.finite_range_coeff.image norm)
    refine le_trans ?_ (le_ciSup fin.bddAbove f.natDegree)
    rw [coeff_natDegree,Int.norm_eq_abs]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hf)
  specialize h (f.map (algebraMap ℤ qbar))
  have cf : (f.map (algebraMap ℤ qbar)).coeff = (fun i => (f.coeff i : qbar)) := by
    ext1; simp
  rw [aeval_map_algebraMap, natDegree_map_eq_of_injective (by exact Int.cast_injective),
    cf, jointDegree_intCast, affineHeight_intCast _ f.finite_range_coeff,
    max_eq_right le, Nat.cast_one,
    show (2 : ℝ) + f.natDegree + 1 = 3 + f.natDegree by ring] at h
  exact h hm

public theorem DirichletBounds.assemblyStep (d : DirichletOverOne)
    (a : AlgebraicBounds) (p : PeriodDirichlet) : DirichletBounds := by
  have h (i : DLIndex) : IntegerBound i.val := by
    have hm : i.val ∈ jointField := (show FT ≤ jointField from le_sup_right)
      (IsMixedTate.periodRing_le_periodField (p i))
    exact integerBound_of_quasi
      ((DirichletOver.all d).transcendental i |>.restrictScalars Int.cast_injective)
      (a.univariate _ (isAlgebraic_algebraMap (⟨_,hm⟩ : jointField)))
  refine ⟨h,?_,?_⟩
  · simpa [DLIndex.zeta_val] using h (DLIndex.zeta 0)
  · rw [DLIndex.catalan_hasSum.tsum_eq]
    exact h _

open Hoffman

public theorem WithDirichlet.assemblyStep (m : MZVOverOne)
    (w : FreeGenerators) (d : DirichletOverOne) : WithDirichlet := by
  let K := F1 ⊔ mzvField
  let := (IntermediateField.inclusion (show F1 ≤ K from le_sup_left)).toAlgebra
  have : IsScalarTower F1 K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  refine (MZVOver.independent m).sumElim_of_tower (S := K) ?_ (DirichletOver.nontriv d)
  rintro _ ⟨i,rfl⟩
  have h : genS i ∈ mzvAlgebra qbar := by
    rw [w.2.2.1]
    exact Algebra.subset_adjoin (Set.mem_range_self (some i))
  exact ⟨⟨_,mzvField_le_iff_algebra.mp le_sup_right h⟩,rfl⟩

end OAI.NumberTheory.Transcendence.MixedTate
