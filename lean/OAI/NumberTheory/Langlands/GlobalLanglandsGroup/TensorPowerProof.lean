module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.TensorPower
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LLCAPI

import OAI.NumberTheory.Langlands.Param.Unramified
import OAI.NumberTheory.Langlands.Param.EulerRoots
import OAI.NumberTheory.Langlands.LocalWeil.MapDegree
import OAI.NumberTheory.Langlands.FinPlace.Indices
import OAI.NumberTheory.Langlands.LocalFieldFundamentalIdentity
import OAI.NumberTheory.Langlands.RingHom.Continuous

/-! Unramified isobars and tensor power traces. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

namespace Isobar

variable [LocalReciprocityGL] [Satake.Classify]

theorem unramified_params (I : Isobar F) (v : FinPlace F) :
    (I.params.finite v).Unramified ↔ I.Unramified v := by
  simp [params, UCusp.params, AutoFamily.params,
    (LocalReciprocityGL.isRec v.Comp).unramified, HilbDual.spherical_toIrr, Unramified]

variable {I : Isobar F} {v : FinPlace F}

theorem Unramified.eulerRoots_params (h : I.Unramified v) :
    (I.params.finite v).eulerRoots = I.satake v := by
  simp only [params, Param.eulerRoots_multiset_sum, Multiset.map_map,
    satake, Multiset.bind, Multiset.join]
  congr 1
  refine Multiset.map_congr rfl fun p hp ↦ ?_
  exact ((LocalReciprocityGL.isRec v.Comp).satake
    ((HilbDual.spherical_toIrr _).mpr (h p hp))).trans (h p hp).satake_toIrr

end Isobar

open LocalMaps WeilDegree

namespace Fun

open Analysis.Langlands Extensions

private theorem localData {f : F →+* E} {v : FinPlace F}
    (b : LocalMaps f) (h : v.UnramOf f) (w : FinFiber f v) :
    (b.mapFin v w).toMonoidHom.range.index = w.val.inertiaDegOf f ∧
    ∀ x, deg ((b.mapFin v w) x).1 = w.val.inertiaDegOf f * deg x.1 := by
  let := f.toAlgebra
  have hw : w.val.restrict (algebraMap F E) = v := w.property
  have hr : ramIndex v.Comp w.val.Comp = 1 :=
    (FinPlace.ramIndex_comp hw).trans (h _ hw)
  have hd : resDegree v.Comp w.val.Comp = w.val.inertiaDegOf f :=
    FinPlace.resDegree_comp hw
  rw [← hd]
  refine ⟨?_, fun x ↦ LocalWeil.deg_map _ _ x.1⟩
  change ((LocalWeil.map _ (b.cont_fin v w)).toMonoidHom.prodMap
    (MonoidHom.id SU2)).range.index = _
  rw [MonoidHom.range_prodMap, Subgroup.index_prod,
    show (MonoidHom.id SU2).range = ⊤ from MonoidHom.range_eq_top.mpr Function.surjective_id,
    Subgroup.index_top, mul_one, LocalWeil.index_map]
  let := normedAlgebraOfIsometry _
    (RingHom.isometry_of_continuous_local _ (b.cont_fin v w))
  change Module.finrank v.Comp w.val.Comp = _
  rw [← ramIndex_mul_resDegree, hr, one_mul]

variable [LocalReciprocityGL] [Satake.Classify]

private theorem psum {I : Isobar F} {v : FinPlace F} (h : I.Unramified v) (a : ℕ) :
    (I.satake v).powerSum a =
      (I.params.finite v).char (((frob _)⁻¹, 1) ^ a) := by
  rw [← h.eulerRoots_params,
    ((I.unramified_params v).mpr h).eulerRoots_frob, Param.powerSum_roots]

theorem tensorPower
    (h : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
      (f : F →+* E), Base f) : TensorPower := by
  intro F E _ _ _ _ f B v hv hu
  let b : LocalMaps f := default
  have eq : (B.ti f).params.finite v =
      ∏ w : FinFiber f v, (B.params.finite w.val).tind (b.mapFin v w) := by
    rw [((h f).ti B b).params]
    rfl
  have hloc (w : FinFiber f v) :=
    ((B.unramified_params _).mpr (hu w)).tind_formula
      (b.good_mapFin v w) (localData b hv w).1 (localData b hv w).2
  have unr : (B.ti f).Unramified v := by
    rw [← Isobar.unramified_params, eq]
    exact Finset.prod_induction _ Param.Unramified
      (fun _ _ ↦ Param.Unramified.mul) Param.unramified_one (fun w _ ↦ (hloc w).1)
  refine ⟨unr, fun a ↦ ?_⟩
  rw [psum unr, eq]
  rw [show Param.char = ⇑(Param.charHom (G := LocalWeil v.Comp × SU2)) from rfl,
    map_prod, Finset.prod_apply]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  simp only [Param.charHom_apply, psum (hu w)]
  exact (hloc w).2 _ (by simp) _

end Fun

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
