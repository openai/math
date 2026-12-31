module

public import OAI.NumberTheory.Langlands.TimeGroup
public import OAI.NumberTheory.Langlands.DistributionDefs
import OAI.LieTheory.Langlands.Ops
import OAI.NumberTheory.Langlands.LieAlg.LieProd

/-!
# Time tests as group tests
-/

public section

namespace OAI.NumberTheory.Langlands.TimeGroup

open LieTheory.Langlands

open scoped ContDiff

variable {G H E : Type*} [TopologicalSpace G] [TopologicalSpace H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma isProperMap_time [CompactSpace G] :
    IsProperMap (fun z : TimeGroup G => z.1.toAdd) :=
  isProperMap_fst_of_compactSpace

variable [Group G] [Group H]

lemma isProperMap_map [CompactSpace G] [T2Space H] (φ : G →ₜ* H) :
    IsProperMap (map φ) :=
  isProperMap_of_comp_of_t2 (map φ).continuous continuous_fst isProperMap_fst_of_compactSpace

variable [IsMatrixLie G]

attribute [local instance 100] LieRing.ofAssociativeRing
lemma smooth_time : Smooth (fun z : TimeGroup G => z.1.toAdd) := by
  have h : Smooth (fun t : Multiplicative ℝ => t.toAdd) := by
    intro g
    simp_rw [LieAlg.exp_real]
    change ContDiff ℝ ∞ (fun X => g.toAdd + LieAlg.equivReal X)
    exact contDiff_const.add LieAlg.equivReal.toLinearEquiv.toContinuousLinearEquiv.contDiff
  exact h.comp_hom (ContinuousMonoidHom.fst (Multiplicative ℝ) G)

lemma isGroupTest_time [CompactSpace G] {f : ℝ → E} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    IsGroupTest (fun z : TimeGroup G => f z.1.toAdd) :=
  ⟨smooth_time.postcomp hf,
    .of_support_subset_isCompact (isProperMap_time.isCompact_preimage hc)
      (fun _ hz => subset_tsupport f hz)⟩

end OAI.NumberTheory.Langlands.TimeGroup
