module

public import OAI.NumberTheory.Langlands.ParamFamily.IsInduction.InductionDefs
public import OAI.NumberTheory.Langlands.LocalEuler
public import OAI.NumberTheory.Langlands.LocalLaws
public import OAI.NumberTheory.Langlands.MotionIndex
public import OAI.NumberTheory.Langlands.PlacesFiber
import OAI.NumberTheory.Langlands.MotionArc.MackeyFinite
import OAI.NumberTheory.Langlands.MackeyWeil
import OAI.NumberTheory.Langlands.ParamInd

/-!
# Induction for full local families
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open _root_.NumberField
open scoped Classical

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {E : Type} [Field E] [NumberField E] {ι' : ClosureHom ℚ E}
  (X : Param (ZF K ι')) (a : MotionArc K ι ι')

private lemma MotionArc.map_goodInd' : Param.GoodInd a.map :=
  ⟨a.map_isOpenEmbedding, inferInstance⟩

namespace Param

open Langlands

theorem dim_ind_motion :
    (X.ind a.map).dim = a.f.base.degree * X.dim := by
  rw [dim_ind _ a.map_goodInd', a.index_map]

variable [Stabilizers K] [FullLocal K] [FullLocalLaws K]

theorem ind_locFin {v : FinPlace F} (P : Prolong K ι v)
    (Q : ∀ w : v.Fiber a.f.base, Prolong K ι' w.1)
    (b : ∀ w, LocalArc P (Q w)) (h : ∀ w, (b w).a.f.base = a.f.base) :
    (X.ind a.map).comp P.locFin =
      ∑ w, (X.comp (Q w).locFin).ind (b w).mapFin := by
  obtain ⟨_,hm⟩ := a.mackey_locFin P Q b h
  exact X.ind_mackey _ _ a.map_goodInd'
    (fun w => ⟨(b w).mapFin_isOpenEmbedding, inferInstance⟩) hm


theorem ind_locInf {v : InfinitePlace F} (P : Prolong K ι v)
    (Q : ∀ w : {w : InfinitePlace E // w.comap a.f.base = v}, Prolong K ι' w.1)
    (b : ∀ w, LocalArc P (Q w)) (h : ∀ w, (b w).a.f.base = a.f.base) :
    (X.ind a.map).comp P.locInf =
      ∑ w, (X.comp (Q w).locInf).ind (LocalWeil.map (b w).g (b w).continuous) := by
  obtain ⟨_,hm⟩ := a.mackey_locInf P Q b h
  exact X.ind_mackey _ _ a.map_goodInd'
    (fun _ => ⟨LocalWeil.isOpenEmbedding_map .., inferInstance⟩) hm

theorem fullFamily_ind_aux
    (hi : ∀ {v : FinPlace F} {P : Prolong K ι v}
        {w : FinPlace E} {Q : Prolong K ι' w} (b : LocalArc P Q),
        IndFinite v.Comp w.Comp b.mapW) :
    (X.ind a.map).fullFamily.IsInduction a.f.base X.fullFamily := by
  constructor
  · intro v
    let P := Prolong.std K ι v
    let Q (w : v.Fiber a.f.base) := Prolong.std K ι' w.1
    choose b h _ using fun w => LocalArc.exists_mapBar P (Q w) a.f.base
      (congrArg Place.finite w.prop)
    exact ⟨fun w => (b w).mapW, fun _ => hi _,
      X.ind_locFin a P Q b h⟩
  · intro v
    let P := Prolong.std K ι v
    let Q (w : {w : InfinitePlace E // w.comap a.f.base = v}) :=
      Prolong.std K ι' w.1
    choose b h _ using fun w => LocalArc.exists_mapBar P (Q w) a.f.base
      (congrArg Place.infinite w.prop)
    exact ⟨_, fun w => (b w).continuous, X.ind_locInf a P Q b h⟩

end OAI.NumberTheory.Langlands.Param
