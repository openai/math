module

public import OAI.NumberTheory.Langlands.ParamBasic
public import OAI.NumberTheory.Langlands.FRep.FRepInductionDefs

/-!
# Induction of parameters

Finite index open embeddings. We take a default value of zero otherwise.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]

open Topology

/-- Open embedding with finite index image. -/
structure GoodInd (f : G →ₜ* H) : Prop where
  isOpenEmbedding : IsOpenEmbedding f
  finiteIndex : f.toMonoidHom.range.FiniteIndex

theorem GoodInd.injective {f : G →ₜ* H} (h : GoodInd f) : Function.Injective f :=
  h.isOpenEmbedding.injective

theorem GoodInd.isOpenMap {f : G →ₜ* H} (h : GoodInd f) : IsOpenMap f :=
  h.isOpenEmbedding.isOpenMap

open Classical in
/-- Induced parameter. -/
@[no_expose] def ind (P : Param G) (f : G →ₜ* H) : Param H :=
  if h : GoodInd f then
    letI := h.finiteIndex
    if hc : (P.rep.ind f.toMonoidHom).IsContinuous then
      (P.rep.ind f.toMonoidHom).toParam hc
    else 0
  else 0

theorem ind_of_not_goodInd (P : Param G) {f : G →ₜ* H} (h : ¬ GoodInd f) :
    P.ind f = 0 := by
  rw [ind, dite_eq_right h]

theorem ind_of_isContinuous (P : Param G) {f : G →ₜ* H} (h : GoodInd f)
    [f.toMonoidHom.range.FiniteIndex] (hc : (P.rep.ind f.toMonoidHom).IsContinuous) :
    P.ind f = (P.rep.ind f.toMonoidHom).toParam hc := by
  rw [ind, dite_eq_left h]
  exact dite_eq_left hc

namespace GoodInd

variable {K L : Type*} [Group K] [Group L] [TopologicalSpace K] [TopologicalSpace L]
  {f : G →ₜ* H}

theorem id : GoodInd (ContinuousMonoidHom.id G) := by
  refine ⟨IsOpenEmbedding.id, ?_⟩
  have h : (ContinuousMonoidHom.id G).toMonoidHom.range = ⊤ :=
    MonoidHom.range_eq_top.mpr Function.surjective_id
  rw [h]
  infer_instance

theorem index_ne_zero (hf : GoodInd f) : f.toMonoidHom.range.index ≠ 0 :=
  hf.finiteIndex.index_ne_zero

theorem comp {g : H →ₜ* K} (hg : GoodInd g) (hf : GoodInd f) :
    GoodInd (g.comp f) := by
  refine ⟨hg.isOpenEmbedding.comp hf.isOpenEmbedding, ⟨?_⟩⟩
  change (g.toMonoidHom.comp f.toMonoidHom).range.index ≠ 0
  rw [MonoidHom.range_comp, Subgroup.index_map_of_injective]
  · exact mul_ne_zero hf.index_ne_zero hg.index_ne_zero
  · exact hg.injective

theorem prodMap {g : K →ₜ* L} (hf : GoodInd f) (hg : GoodInd g) :
    GoodInd (f.prodMap g) := by
  refine ⟨hf.isOpenEmbedding.prodMap hg.isOpenEmbedding, ⟨?_⟩⟩
  change (f.toMonoidHom.prodMap g.toMonoidHom).range.index ≠ 0
  rw [MonoidHom.range_prodMap, Subgroup.index_prod]
  exact mul_ne_zero hf.index_ne_zero hg.index_ne_zero

end GoodInd
end OAI.NumberTheory.Langlands.Param
