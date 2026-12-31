module

public import OAI.NumberTheory.Langlands.PlaceFamily
import OAI.NumberTheory.Langlands.Place.Approximation
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Trace, norm, basis

Formulas for the tensor decomposition. We derive the trace/norm formulas
directly from the corresponding decomposition of sets of embeddings.
-/

public noncomputable section

open Module
open scoped TensorProduct

namespace OAI.NumberTheory.Langlands.PlaceFamily

variable {K L k ι : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [NontriviallyNormedField k] [LocalFld k] [Algebra K L] [Algebra K k]
  {w : ι → Place L} [∀ i, NormedAlgebra k (w i).Comp]
  [∀ i, IsScalarTower K k (w i).Comp] (h : PlaceFamily K k w)

include h in
lemma map_norm [Fintype ι] (x : L) :
    algebraMap K k (Algebra.norm K x) =
      ∏ i, Algebra.norm k (algebraMap L (w i).Comp x) := by
  have := fun i => LocalFld.finiteDimensional k (w i).Comp
  apply (algebraMap k (AlgClosure k)).injective
  rw [← IsScalarTower.algebraMap_apply, map_prod, Algebra.norm_eq_prod_embeddings,
    ← h.embEquiv.prod_comp, Fintype.prod_sigma]
  simp only [Algebra.norm_eq_prod_embeddings, embEquiv_apply]

include h in
lemma map_trace [Fintype ι] (x : L) :
    algebraMap K k (Algebra.trace K L x) =
      ∑ i, Algebra.trace k (w i).Comp (algebraMap L _ x) := by
  have := fun i => LocalFld.finiteDimensional k (w i).Comp
  apply (algebraMap k (AlgClosure k)).injective
  rw [← IsScalarTower.algebraMap_apply, map_sum, trace_eq_sum_embeddings,
    ← h.embEquiv.sum_comp, Fintype.sum_sigma]
  simp only [trace_eq_sum_embeddings, embEquiv_apply]

variable {J : Type*} (b : Basis J K L)

/-- Transport a global basis to a basis of the product of completions. -/
def basis [Finite ι] : Basis J k (Π i, (w i).Comp) :=
  (b.baseChange k).map h.tensorEquiv.toLinearEquiv

lemma basis_apply [Finite ι] (j) :
    h.basis b j = algebraMap L _ (b j) := by
  simp [basis, tensorEquiv_tmul]

lemma basis_repr_algebraMap [Finite ι] (x : L) (j) :
    (h.basis b).repr (algebraMap L _ x) j = algebraMap K k (b.repr x j) := by
  have he : h.tensorEquiv ((1 : k) ⊗ₜ[K] x) = algebraMap L _ x := by
    rw [tensorEquiv_tmul, map_one, one_mul]
  rw [← he, basis, Basis.map_repr, LinearEquiv.trans_apply]
  change (b.baseChange k).repr (h.tensorEquiv.symm (h.tensorEquiv _)) j = _
  rw [h.tensorEquiv.symm_apply_apply, Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]

lemma basis_repr [Fintype ι] [Finite J] [DecidableEq J] (x) (j) :
    (h.basis b).repr x j =
      ∑ i, Algebra.trace k (w i).Comp (x i * algebraMap L _ (b.traceDual j)) := by
  have := fun i => LocalFld.finiteDimensional k (w i).Comp
  induction x using (Place.denseRange_pi w h.inj).induction_on with
  | hp =>
    exact isClosed_eq ((h.basis b).coord j).continuous_of_finiteDimensional
      (continuous_finsetSum _ fun i _ =>
        (Algebra.trace k (w i).Comp).continuous_of_finiteDimensional.comp'
          ((continuous_apply i).mul continuous_const))
  | ih y =>
    simp only [basis_repr_algebraMap, Pi.algebraMap_apply, ← map_mul]
    rw [← h.map_trace]
    congr 1
    exact (congrArg (fun b : Basis J K L => b.repr y j) b.traceDual_traceDual.symm).trans
      (b.traceDual.traceDual_repr_apply y j)

end OAI.NumberTheory.Langlands.PlaceFamily
