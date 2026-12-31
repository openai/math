module

public import OAI.NumberTheory.Langlands.TensorIndBasic
public import OAI.NumberTheory.Langlands.UnitaryDefs
import OAI.NumberTheory.Langlands.Param.Unitary
import OAI.NumberTheory.Langlands.FRep.UOpsMatrix
import OAI.NumberTheory.Langlands.FRep.UnitaryCriterion

/-! # Tensor induction preserves unitarity -/

public section

namespace OAI.NumberTheory.Langlands

open RepresentationTheory.Langlands

variable {G : Type} {H : Type*} [Group G] [Group H]
variable [TopologicalSpace G] [TopologicalSpace H] [SeparatelyContinuousMul G]

namespace FRep

open Module Topology

theorem UNITARY.tind {X : FRep ℂ H} (h : X.UNITARY)
    {f : H →* G} [f.range.FiniteIndex] (hf : IsOpenEmbedding f)
    (s : CosetSection f := default) :
    (X.tind f hf.injective s).UNITARY := by
  classical
  let := Fintype.ofFinite (G ⧸ f.range)
  obtain ⟨_, b, hb⟩ := h.exists_basis
  refine unitary_of_matrix (Basis.piTensorProduct fun _ ↦ b) (h.isContinuous.tind hf s) ?_
  intro g
  ext p q
  rw [Matrix.conjTranspose_apply, X.toMatrix_tind _ s b, X.toMatrix_tind _ s b]
  rw [star_prod, ← Equiv.prod_comp (MulAction.toPerm g)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [MulAction.toPerm_apply, s.cocycle_inv_smul hf.injective, hb, inv_smul_smul]
  rfl

end FRep

namespace Param

theorem Unitary.tind {P : Param H} (h : P.Unitary) (f : H →ₜ* G) :
    (P.tind f).Unitary := by
  by_cases hf : GoodInd f
  · let := hf.finiteIndex
    rw [← P.toParam_rep, ← FRep.toParam_tind _ _ hf]
    exact (h.rep.tind hf.isOpenEmbedding).unitary_toParam
  · rw [tind_of_not_goodInd _ hf]
    exact unitary_zero

/-- For unitary input `tind` is represented by literal tensor induction,
without any loss to semisimplification. -/
theorem Unitary.rep_tind {P : Param H} (h : P.Unitary) {f : H →ₜ* G}
    [f.toMonoidHom.range.FiniteIndex] (hf : GoodInd f)
    (s : CosetSection f.toMonoidHom := default) :
    (P.tind f).rep.Iso (P.rep.tind f.toMonoidHom hf.injective s) := by
  nth_rw 1 [← P.toParam_rep]
  rw [← FRep.toParam_tind _ _ hf s]
  exact (h.rep.tind hf.isOpenEmbedding s).semisimple.rep_toParam _

end Param
end OAI.NumberTheory.Langlands
