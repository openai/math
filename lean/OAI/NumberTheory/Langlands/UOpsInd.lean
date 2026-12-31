module

public import OAI.NumberTheory.Langlands.URep.Class.UOpsDefs
public import OAI.NumberTheory.Langlands.Param.IndDefs
public import OAI.NumberTheory.Langlands.FRep.Class.ClassDefs
import OAI.NumberTheory.Langlands.FRep.InductionClass
import OAI.NumberTheory.Langlands.FRep.Continuity
import OAI.NumberTheory.Langlands.FRep.UOpsMatrix
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.URep.URepBasic

/-!
# Unitarity under induction

Direct proof using the norm. Induction on unitary classes as in `Param.ind`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Function Topology

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]

namespace FRep

open RepresentationTheory.Langlands

variable {X : FRep ℂ G}

open scoped InnerProductSpace

theorem unitary_of_isometric_model {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (hc : X.IsContinuous) (i : X →ₗ[ℂ] V) (hi : Injective i)
    (h : ∀ g x, ‖i (X.ρ g x)‖ = ‖i x‖) : X.UNITARY := by
  let := NormedAddCommGroup.induced X V i hi
  let : InnerProductSpace ℂ X := InnerProductSpace.induced i
  let b := stdOrthonormalBasis ℂ X
  apply unitary_of_matrix b.toBasis hc
  intro g
  ext k l
  simp only [Matrix.conjTranspose_apply, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.repr_apply_apply]
  have hm (x y : X) : ⟪X.ρ g x, X.ρ g y⟫_ℂ = ⟪x, y⟫_ℂ :=
    (⟨X.ρ g, h g⟩ : X →ₗᵢ[ℂ] X).inner_map_map x y
  rw [← hm, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
    Module.End.one_apply]
  exact (inner_conj_symm _ _).symm

variable {f : G →* H} [f.range.FiniteIndex] [SeparatelyContinuousMul H]

theorem UNITARY.ind_of_open (h : X.UNITARY) (hf : IsOpenMap f) :
    (X.ind f).UNITARY := by
  obtain ⟨Y, e⟩ := h
  rw [(e.ind f).unitary]
  let s : CosetSection f := default
  let j := Y.rep.indCoords f s
  let := Fintype.ofFinite (H ⧸ f.range)
  let L := (WithLp.linearEquiv 2 ℂ (H ⧸ f.range → Y.Space)).symm
  refine unitary_of_isometric_model (Y.isContinuous_rep.ind_of_open hf)
    (L.toLinearMap ∘ₗ j) (L.injective.comp (Y.rep.indCoords_injective f s)) fun g x ↦ ?_
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ fun i ↦ ?_
  congr 1
  let : Norm Y.rep := inferInstanceAs (Norm Y.Space)
  change ‖(j ((Y.rep.ind f).ρ g x) i : Y.Space)‖ = _
  unfold j
  rw [indCoords_ρ']
  exact Y.norm_act _ _

theorem UNITARY.ind (h : X.UNITARY) (hf : IsOpenEmbedding f) :
    (X.ind f).UNITARY :=
  h.ind_of_open hf.isOpenMap

theorem Class.UNITARY.ind_of_open {x : Class ℂ G} (h : x.UNITARY) (hf : IsOpenMap f) :
    (x.ind f).UNITARY :=
  Class.unitary_cl.mpr (h.out.ind_of_open hf)

theorem Class.UNITARY.ind {x : Class ℂ G} (h : x.UNITARY) (hf : IsOpenEmbedding f) :
    (x.ind f).UNITARY :=
  h.ind_of_open hf.isOpenMap

end FRep

namespace URep.Class

open Param (GoodInd)

variable [SeparatelyContinuousMul H] (x y : Class G) (z : Class H)

open Classical in
/-- Induction along a finite-index open embedding; by convention zero otherwise,
as in `Param.ind`. -/
@[no_expose] def ind (f : G →ₜ* H) : Class H :=
  if h : GoodInd f then
    letI := h.finiteIndex
    ⟨x.toClass.ind f.toMonoidHom, x.unitary.ind h.isOpenEmbedding⟩
  else 0

variable {f : G →ₜ* H}

theorem ind_of_not_goodInd (h : ¬ GoodInd f) : x.ind f = 0 := by
  erw [ind, dite_eq_right h]

theorem toClass_ind [f.toMonoidHom.range.FiniteIndex] (h : GoodInd f) :
    (x.ind f).toClass = x.toClass.ind f.toMonoidHom := by
  erw [ind, dite_eq_left h]
  rfl

theorem rep_ind [f.toMonoidHom.range.FiniteIndex] (h : GoodInd f) :
    (x.ind f).rep.Iso (x.rep.ind f.toMonoidHom) := by
  rw [← FRep.cl_eq_iff, rep_cl, toClass_ind _ h, FRep.cl_ind, rep_cl]

theorem dim_ind (h : GoodInd f) :
    (x.ind f).dim = f.toMonoidHom.range.index * x.dim := by
  let := h.finiteIndex
  rw [← dim_toClass, toClass_ind _ h, FRep.Class.dim_ind _ h.injective, dim_toClass]

theorem homDim_ind (h : GoodInd f) : z.homDim (x.ind f) = (z.comp f).homDim x := by
  let := h.finiteIndex
  rw [← homDim_toClass, toClass_ind _ h, FRep.Class.homDim_ind]
  rfl

theorem homDim_ind_left (h : GoodInd f) : (x.ind f).homDim z = x.homDim (z.comp f) := by
  let := h.finiteIndex
  rw [← homDim_toClass, toClass_ind _ h, FRep.Class.homDim_ind_left _ _ h.injective]
  rfl

variable (f)

@[simp] theorem ind_zero : (0 : Class G).ind f = 0 := by
  by_cases h : GoodInd f
  · let := h.finiteIndex
    apply ext
    simp [toClass_ind _ h]
  · exact ind_of_not_goodInd _ h

@[simp] theorem ind_add : (x + y).ind f = x.ind f + y.ind f := by
  by_cases h : GoodInd f
  · let := h.finiteIndex
    apply ext
    simp [toClass_ind _ h]
  · simp [ind_of_not_goodInd _ h]

/-- Induction as an additive hom. -/
def indHom : Class G →+ Class H where
  toFun x := x.ind f
  map_zero' := ind_zero f
  map_add' x y := ind_add x y f

@[simp] theorem indHom_apply : indHom f x = x.ind f := rfl

@[simp] theorem ind_sum {ι : Type*} (s : Finset ι) (v : ι → Class G) :
    (∑ i ∈ s, v i).ind f = ∑ i ∈ s, (v i).ind f :=
  map_sum (indHom f) v s

@[simp] theorem dual_ind : (x.ind f).dual = x.dual.ind f := by
  by_cases h : GoodInd f
  · let := h.finiteIndex
    apply ext
    rw [toClass_dual, toClass_ind _ h, toClass_ind _ h, toClass_dual,
      FRep.Class.dual_ind _ h.injective]
  · simp [ind_of_not_goodInd _ h]

theorem mul_ind : z * x.ind f = (z.comp f * x).ind f := by
  by_cases h : GoodInd f
  · let := h.finiteIndex
    apply ext
    rw [toClass_mul, toClass_ind _ h, toClass_ind _ h, toClass_mul, toClass_comp,
      FRep.Class.mul_ind]
    rfl
  · simp [ind_of_not_goodInd _ h]

theorem ind_mul : x.ind f * z = (x * z.comp f).ind f := by
  rw [mul_comm, mul_ind, mul_comm]

theorem ind_comp : (z.comp f).ind f = z * (1 : Class G).ind f := by
  rw [mul_ind, mul_one]

@[simp] theorem ind_id : z.ind (.id H) = z := by
  have h : GoodInd (.id H) := .id
  let := h.finiteIndex
  apply ext
  rw [toClass_ind _ h]
  exact z.toClass.ind_id

variable {f} {K : Type*} [Group K] [TopologicalSpace K] [SeparatelyContinuousMul K]

theorem ind_trans {g : H →ₜ* K} (hf : GoodInd f) (hg : GoodInd g) :
    (x.ind f).ind g = x.ind (g.comp f) := by
  let := hf.finiteIndex
  let := hg.finiteIndex
  let := (hg.comp hf).finiteIndex
  apply ext
  rw [toClass_ind _ hg, toClass_ind _ hf, toClass_ind _ (hg.comp hf)]
  exact x.toClass.ind_trans _ _

end URep.Class
end OAI.NumberTheory.Langlands
