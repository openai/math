module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocMackey.Mackey
public import OAI.NumberTheory.Langlands.Param.Family
public import OAI.NumberTheory.Langlands.LocalMaps

import OAI.NumberTheory.Langlands.MotionIndex
import OAI.NumberTheory.Langlands.ParamInd
import OAI.NumberTheory.Langlands.TensorIndMackey

/-! # Localization commutes with restriction, induction and tensor induction -/

public section

open NumberField
open scoped Classical

namespace OAI.NumberTheory.Langlands

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

open GlobalLanglandsGroup LocalMaps

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {ι : ClosureHom ℚ F} {κ : ClosureHom ℚ E}
  (a : MotionArc K ι κ) (b : LocalMaps a.f.base)

theorem MotionArc.paramGoodInd : Param.GoodInd a.map :=
  ⟨a.map_isOpenEmbedding, inferInstance⟩

namespace Param

open RepresentationTheory.Langlands

variable [HasLoc K] [LocMackey K]

private theorem mackeyFin (v : FinPlace F) :
    ∃ r, MackeyCondition a.map.toMonoidHom (_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.locFin K ι v).toMonoidHom
      (fun w : FinFiber a.f.base v ↦ (_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.locFin K κ w.val).toMonoidHom)
      (fun w ↦ (b.mapFin v w).toMonoidHom) r :=
  LocMackey.fin a v Subtype.val Subtype.val_injective
    (fun w ↦ ⟨fun h ↦ ⟨⟨w, h⟩, rfl⟩, by rintro ⟨w, rfl⟩; exact w.property⟩)
    (b.finite v) (b.cont_fin v) (b.comm_fin v)

private theorem mackeyInf (v : InfinitePlace F) :
    ∃ r, MackeyCondition a.map.toMonoidHom (_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.locInf K ι v).toMonoidHom
      (fun w : InfFiber a.f.base v ↦ (_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.locInf K κ w.val).toMonoidHom)
      (fun w ↦ (b.mapInf v w).toMonoidHom) r :=
  LocMackey.inf a v Subtype.val Subtype.val_injective
    (fun w ↦ ⟨fun h ↦ ⟨⟨w, h⟩, rfl⟩, by rintro ⟨w, rfl⟩; exact w.property⟩)
    (b.infinite v) (b.cont_inf v) (b.comm_inf v)

theorem locFamily_arc (P : Param (ZF K ι)) :
    (P.comp a.map).locFamily = P.locFamily.bc b := by
  apply ParamFamily.ext
  · exact P.dim_comp _
  · funext w
    let v := w.restrict a.f.base
    let i : FinFiber a.f.base v := ⟨w, rfl⟩
    obtain ⟨r, h⟩ := mackeyFin a b v
    change (P.comp a.map).comp (_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.locFin K κ w) =
      (P.comp (_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.locFin K ι v)).comp (b.mapFin v i)
    ext x
    rw [char_comp, char_comp, char_comp, char_comp, ← P.char_conj (r i)]
    exact congrArg P.char (mul_inv_eq_iff_eq_mul.mpr (h.comm i x).symm)
  · funext w
    let v := w.comap a.f.base
    let i : InfFiber a.f.base v := ⟨w, rfl⟩
    obtain ⟨r, h⟩ := mackeyInf a b v
    change (P.comp a.map).comp (_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.locInf K κ w) =
      (P.comp (_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.locInf K ι v)).comp (b.mapInf v i)
    ext x
    rw [char_comp, char_comp, char_comp, char_comp, ← P.char_conj (r i)]
    exact congrArg P.char (mul_inv_eq_iff_eq_mul.mpr (h.comm i x).symm)

theorem locFamily_ind (Q : Param (ZF K κ)) :
    (Q.ind a.map).locFamily = Q.locFamily.ind b := by
  apply ParamFamily.ext
  · rw [locFamily_dim, Q.dim_ind a.paramGoodInd, a.index_map]
    rfl
  · funext v
    obtain ⟨r, h⟩ := mackeyFin a b v
    exact Q.ind_mackey _ _ a.paramGoodInd (b.good_mapFin v) h
  · funext v
    obtain ⟨r, h⟩ := mackeyInf a b v
    exact Q.ind_mackey _ _ a.paramGoodInd (b.good_mapInf v) h

theorem locFamily_tind (Q : Param (ZF K κ)) :
    (Q.tind a.map).locFamily = Q.locFamily.tind b := by
  apply ParamFamily.ext
  · rw [locFamily_dim, Q.dim_tind a.paramGoodInd, a.index_map]
    rfl
  · funext v
    obtain ⟨r, h⟩ := mackeyFin a b v
    exact Q.tind_mackey a.paramGoodInd (b.good_mapFin v) h
  · funext v
    obtain ⟨r, h⟩ := mackeyInf a b v
    exact Q.tind_mackey a.paramGoodInd (b.good_mapInf v) h

end Param

end OAI.NumberTheory.Langlands
