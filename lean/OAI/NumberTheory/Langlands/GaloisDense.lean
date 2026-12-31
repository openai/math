module

public import OAI.NumberTheory.Langlands.GaloisMap
public import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure

import Mathlib.Analysis.Normed.Field.Approximation

/-!
# Dense maps on algebraic closures
-/

public section
open Polynomial

namespace OAI.NumberTheory.Langlands

theorem dense_algebraic {F K A : Type} [Field F] [NontriviallyNormedField K]
    [NontriviallyNormedField A] [NormedAlgebra K A]
    [IsAlgClosed A] [Algebra.IsAlgebraic K A]
    [Algebra F K] [Algebra F A] [IsScalarTower F K A]
    (dense : DenseRange (algebraMap F K)) :
    Dense {x : A | IsAlgebraic F x} := by
  rw [Metric.dense_iff]
  intro x r hr
  let f := minpoly K x
  have hix : IsIntegral K x := Algebra.IsIntegral.isIntegral _
  have hf : f.Monic := minpoly.monic hix
  have hd : f.natDegree ≠ 0 := (minpoly.natDegree_pos hix).ne'
  have hm : 0 < max ‖x‖ 1 := lt_max_of_lt_right zero_lt_one
  have ht : 0 < (f.natDegree : ℝ) + 1 := by positivity
  have h : 0 < (r / max ‖x‖ 1) ^ f.natDegree / (f.natDegree + 1 : ℝ) := by positivity
  obtain ⟨g, hg, deg, coeff⟩ :=
    exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt dense hf h
  obtain ⟨y, hy, hy'⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt h
    (show aeval x f = 0 from minpoly.aeval ..) hf (hg.map _)
    (by rw [natDegree_map, deg]) coeff (IsAlgClosed.splits _)
  rw [mul_div_cancel₀ _ ht.ne', Real.pow_rpow_inv_natCast (div_pos hr hm).le hd,
    div_mul_cancel₀ _ hm.ne'] at hy'
  refine ⟨y, ?_, g, hg.ne_zero, ?_⟩
  · rwa [Metric.mem_ball, dist_comm, dist_eq_norm]
  rw [aroots_def, map_map, ← IsScalarTower.algebraMap_eq, mem_roots', IsRoot.def,
    eval_map_algebraMap] at hy
  exact hy.2


namespace ClosureHom

variable {F K : Type} [Field F] [NontriviallyNormedField K] [AlgClosure.HasVal K]

open IntermediateField in
lemma denseRange_bar (f : ClosureHom F K) (h : DenseRange f.base) : DenseRange f.bar := by
  let := f.base.toAlgebra
  let := f.bar.toAlgebra
  have : IsScalarTower F (AlgClosure F) (AlgClosure K) :=
    .of_algebraMap_eq fun x => (f.commutes x).symm
  refine (dense_algebraic (F := F) (K := K) (A := AlgClosure K) h).mono ?_
  intro x hx
  have hx' : IsIntegral (AlgClosure F) x := (show IsAlgebraic F x from hx).isIntegral.tower_top
  have := adjoin.finiteDimensional hx'
  show x ∈ (⊥ : IntermediateField (AlgClosure F) (AlgClosure K))
  rw [← eq_bot_of_isAlgClosed_of_isAlgebraic (AlgClosure F)⟮x⟯]
  exact mem_adjoin_simple_self _ _

lemma galMap_injective_of_denseRange [CompleteSpace K] (f : ClosureHom F K)
    (h : DenseRange f.base) : Function.Injective f.galMap := by
  intro σ τ e
  ext x
  refine (f.denseRange_bar h).induction_on x
    (isClosed_eq (continuous_const_smul σ) (continuous_const_smul τ)) ?_
  intro y
  change σ _ = τ _
  rw [← f.bar_galMap, ← f.bar_galMap, e]

end ClosureHom

end OAI.NumberTheory.Langlands
