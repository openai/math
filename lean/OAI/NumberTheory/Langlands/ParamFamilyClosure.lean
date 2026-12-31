module

public import OAI.NumberTheory.Langlands.ParamFamily.InductionAPI
public import OAI.NumberTheory.Langlands.ParamFamily.InductionLocalAPI
public import OAI.NumberTheory.Langlands.ParamFamily.EulerAPI
public import OAI.NumberTheory.Langlands.IndFiniteAPI
import OAI.NumberTheory.Langlands.ParamFamily.InductionImpl
import OAI.NumberTheory.Langlands.ParamFamily.EulerImpl
import OAI.NumberTheory.Langlands.NumberField.InfinitePlace.Arch
import OAI.NumberTheory.Langlands.FiniteInd
import OAI.NumberTheory.Langlands.Param.EulerRoots
import OAI.NumberTheory.Langlands.LocalFieldFundamentalIdentity
import OAI.NumberTheory.Langlands.RingHom.Continuous

public section

open NumberField OAI.NumberTheory.Langlands.NumberField
open scoped Classical

namespace OAI.NumberTheory.Langlands

open Analysis.Langlands Langlands

theorem Param.extensionAPI : Param.ExtensionAPI := by
  constructor
  intro K L _ _ _ _ _ _ W _ _ _ _ W' _ _ _ _ i g h f hf hq hq'
  refine ⟨h.goodInd, h.compatible, fun P ↦ ?_⟩
  let := normedAlgebraOfIsometry f (f.isometry_of_continuous_local hf)
  have hd : h.compatible.d = resDegree K L := by
    apply (pow_right_strictMono₀ (show 1 < WeilDegree.q W from WeilDegree.one_lt_q)).injective
    dsimp only
    rw [← h.compatible.q_eq, hq', hq, resCard_eq_pow K L]
  have hdeg : f.degree = ramIndex K L * resDegree K L :=
    (ramIndex_mul_resDegree K L).symm
  refine Param.augArtin_eq_of_artin K L f hf ?_ ?_
  · rw [Param.dim_ind_sp P h.goodInd, h.index, hd, hdeg]
  · rw [Param.artin_ind P h, hd]

namespace ParamFamily

theorem eulerTheory : EulerTheory where
  eulerLaws := eulerLawsOfAbsDegree InfinitePlace.absDegree_comp

theorem inductionLocalAPI : InductionLocalAPI where
  euler_poly := by
    intro F _ _ W _ _ _ _ E _ _ W' _ _ _ _ P f Q hi hq hq' v
    obtain ⟨i,h,e⟩ := hi.finite v
    rw [e, Param.euler_sum,
      Finset.prod_subtype (v.over f) (p := fun w ↦ w.restrict f = v) (by simp)]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    have hd : (h w).compatible.d = resDegree v.Comp w.val.Comp := by
      apply (pow_right_strictMono₀ (show 1 < WeilDegree.q (W v) from WeilDegree.one_lt_q)).injective
      dsimp only
      rw [← (h w).compatible.q_eq, hq', hq, IsInduction.q_pow w.property]
    rw [Param.euler_ind _ (h w).toGoodInd (h w).compatible, hd]
    rfl
  artin := IsInduction.artin'

theorem inductionTheoryClosed : InductionTheory :=
  @inductionTheory eulerTheory inductionLocalAPI

end ParamFamily

end OAI.NumberTheory.Langlands
