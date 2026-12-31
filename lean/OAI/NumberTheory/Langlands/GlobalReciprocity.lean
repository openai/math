module

public import OAI.NumberTheory.Langlands.GlobalArtin
public import OAI.NumberTheory.Langlands.LocalReciprocity.Reciprocity
public import OAI.NumberTheory.Langlands.TraceNorm

import OAI.NumberTheory.Langlands.ContinuousMonoidHom.Desc
import OAI.NumberTheory.Langlands.AdeleInduction

/-!
# Global class field theory

Interface. Results in namespace `GlobalReciprocity`.
-/

public section

open OAI.GroupTheory.Langlands

namespace OAI.NumberTheory.Langlands

open Topology

/-- Global reciprocity theorem. -/
class GlobalReciprocity : Prop where
  isArtGlobal (F : Type) [Field F] [NumberField F] : IsArtGlobal F (artGlobal F)
  isOpenQuotientMap_artGlobal (F : Type) [Field F] [NumberField F] :
    IsOpenQuotientMap (artGlobal F)
  ker_artGlobal (F : Type) [Field F] [NumberField F] :
    (artGlobal F).toMonoidHom.ker = Subgroup.connectedComponentOfOne (IdeleClass F)
  artGlobal_norm {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    (f : ClosureHom F E) (x : IdeleClass E) :
    artGlobal F (IdeleClass.norm f.base x) = TopAb.map f.galMap (artGlobal E x)
  artGlobal_map {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    (f : ClosureHom F E) (x : IdeleClass F) :
    artGlobal E (IdeleClass.map f.base x) = TopAb.transfer f.galMap (artGlobal F x)
  norm_pullback {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    (f : ClosureHom F E) (x : IdeleClass F) (σ : TopAb (AbsGal E))
    (h : artGlobal F x = TopAb.map f.galMap σ) :
    ∃ y : IdeleClass E, IdeleClass.norm f.base y = x ∧ artGlobal E y = σ

theorem IsArtGlobal.eq {F : Type} [Field F] [NumberField F]
    {φ : IdeleClass F →ₜ* TopAb (AbsGal F)} (h : IsArtGlobal F φ) :
    φ = artGlobal F := by
  apply IdeleClass.hom_ext_single
  intro v x
  rw [h v v.loc rfl, isArtGlobal_choice F ⟨_, h⟩ v v.loc rfl]

end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.GlobalReciprocity

open Topology
open LocalWeil LocalReciprocity

variable [GlobalReciprocity] (F : Type) [Field F] [NumberField F]

theorem surjective_artGlobal : Function.Surjective (artGlobal F) :=
  (isOpenQuotientMap_artGlobal F).surjective

variable {F}

theorem artGlobal_single (v : Place F) (x : v.Compˣ) :
    artGlobal F (IdeleClass.single v x) = TopAb.map v.loc.galMap (artLocal _ x) :=
  isArtGlobal F v v.loc rfl x

theorem artGlobal_single_classArith [LocalReciprocity] (v : Place F)
    (f : ClosureHom F v.Comp) (hf : f.base = algebraMap F v.Comp) (w : LocalWeil v.Comp) :
    artGlobal F (IdeleClass.single v (classArith _ w)) =
      TopAb.mk _ (f.galMap (toGalois _ w)) := by
  rw [isArtGlobal F v f hf, artLocal_classArith, TopAb.map_mk]

theorem mem_norm_iff {E : Type} [Field E] [NumberField E]
    (f : ClosureHom F E) (x : IdeleClass F) :
    x ∈ (IdeleClass.norm f.base).toMonoidHom.range ↔
      artGlobal F x ∈ (TopAb.map f.galMap).toMonoidHom.range := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, (artGlobal_norm f y).symm⟩
  · rintro ⟨σ, h⟩; exact (norm_pullback f x σ h.symm).imp fun _ => And.left

section Desc

variable {A : Type*} [Group A] [TopologicalSpace A] [TotallyDisconnectedSpace A]

theorem exists_desc (χ : IdeleClass F →ₜ* A) :
    ∃ ψ : TopAb (AbsGal F) →ₜ* A, ∀ x, ψ (artGlobal F x) = χ x := by
  apply ContinuousMonoidHom.exists_descAlong _ _ (isOpenQuotientMap_artGlobal F).isQuotientMap
  rw [ker_artGlobal]
  intro x hx
  have : χ x ∈ connectedComponent (χ 1) := χ.continuous.mapsTo_connectedComponent 1 hx
  rw [map_one, totallyDisconnectedSpace_iff_connectedComponent_singleton.mp inferInstance]
    at this
  exact this

variable [LocalReciprocity]

theorem exists_desc_classArith (χ : Idele F →ₜ* A)
    (h : ∀ x, χ (Idele.principal F x) = 1) :
    ∃ ψ : AbsGal F →ₜ* A,
      ∀ (v : Place F) (f : ClosureHom F v.Comp), f.base = algebraMap F v.Comp →
        ∀ w : LocalWeil v.Comp,
          ψ (f.galMap (toGalois _ w)) = χ (Idele.single v (classArith _ w)) := by
  obtain ⟨ψ, hψ⟩ := exists_desc (IdeleClass.lift χ h)
  refine ⟨ψ.comp (TopAb.mk _), fun v f hf w => ?_⟩
  rw [ContinuousMonoidHom.coe_comp, Function.comp_apply,
      ← artGlobal_single_classArith v f hf, hψ,
    IdeleClass.lift_single]

theorem exists_desc_classGeom (χ : Idele F →ₜ* A)
    (h : ∀ x, χ (Idele.principal F x) = 1) :
    ∃ ψ : AbsGal F →ₜ* A,
      ∀ (v : Place F) (f : ClosureHom F v.Comp), f.base = algebraMap F v.Comp →
        ∀ w : LocalWeil v.Comp,
          ψ (f.galMap (toGalois _ w)) = χ (Idele.single v (classGeom _ w)) := by
  obtain ⟨ψ, hψ⟩ := exists_desc_classArith (χ.comp (ContinuousMonoidHom.inv _)) (by
    intro x
    change χ (Idele.principal F x)⁻¹ = 1
    rw [← map_inv, h])
  refine ⟨ψ, fun v f hf w => ?_⟩
  rw [hψ v f hf, classGeom_apply, map_inv]
  rfl

end Desc

theorem ext_of_local [LocalReciprocity] {A : Type*} [CommGroup A] [TopologicalSpace A] [T2Space A]
    (f g : AbsGal F →ₜ* A)
    (h : ∀ (v : Place F) (w : LocalWeil v.Comp),
      f (v.loc.galMap (toGalois _ w)) = g (v.loc.galMap (toGalois _ w))) :
    f = g := by
  have e : (TopAb.lift f).comp (artGlobal F) = (TopAb.lift g).comp (artGlobal F) := by
    apply IdeleClass.hom_ext_single
    intro v a
    obtain ⟨w, rfl⟩ := surjective_classArith _ a
    simp only [ContinuousMonoidHom.coe_comp, Function.comp_apply,
      artGlobal_single_classArith v v.loc rfl,
      TopAb.lift_mk, h]
  ext σ
  rw [← TopAb.lift_mk, ← TopAb.lift_mk g]
  obtain ⟨x, hx⟩ := surjective_artGlobal _ (TopAb.mk _ σ)
  rw [← hx]
  exact DFunLike.congr_fun e x

end OAI.NumberTheory.Langlands.GlobalReciprocity
