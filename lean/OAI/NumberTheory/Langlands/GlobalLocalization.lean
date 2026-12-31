module

public import OAI.NumberTheory.Langlands.GlobalBasic
public import OAI.NumberTheory.Langlands.LocalWeil.LocalMap

import OAI.NumberTheory.Langlands.MotionArc.ArcProperties

/-!
# Localization in the global Weil group
-/

public section
noncomputable section

open Topology

namespace OAI.NumberTheory.Langlands

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

/-- Localization in terms of compatibility on all field subgroups.
The last axiom describes this for a square of embeddings over `a.f`,
namely
```text
F → E
↓   ↓
v → v'
```
The choice of motion arc accounts for transport between chosen
positions of F and E in the algebraic closure. -/
structure ClassFamily.IsLoc (P : ClassFamily K) (ι : ClosureHom ℚ F)
    (v : Place F) (f : ClosureHom F v.Comp)
    (l : LocalWeil v.Comp →ₜ* ZF K ι) : Prop where
  base : f.base = algebraMap F v.Comp
  gal (w : LocalWeil v.Comp) : ZF.gal K ι (l w) = f.galMap (LocalWeil.toGalois _ w)
  square {E : Type} [Field E] [NumberField E] {ι' : ClosureHom ℚ E}
    (a : MotionArc K ι ι') (v' : Place E)
    (f' : ClosureHom E v'.Comp) (hf' : f'.base = algebraMap E v'.Comp)
    (g : ClosureHom v.Comp v'.Comp) (hg : Continuous g.base)
    (h : g.comp f = f'.comp a.f)
    (w : LocalWeil v'.Comp) (x : ZF K ι')
    (e : a.map x = l (LocalWeil.map g hg w)) :
    P.cl ι' x = IdeleClass.single v' (LocalWeil.classArith _ w)

/-- Localization over a given embedding `f`. -/
abbrev IsWeilLocalization (ι : ClosureHom ℚ F)
    (v : Place F) (f : ClosureHom F v.Comp)
    (l : LocalWeil v.Comp →ₜ* GW ι) : Prop :=
  GW.family.IsLoc ι v f l

open Classical in
/-- A chosen localization over a given embedding. -/
def GW.loc (ι : ClosureHom ℚ F) (v : Place F) (f : ClosureHom F v.Comp) :
    LocalWeil v.Comp →ₜ* GW ι :=
  if h : ∃ l, IsWeilLocalization ι v f l then h.choose else 1

/-- Default localization (over `v.loc`). -/
abbrev GW.placeLoc (ι : ClosureHom ℚ F) (v : Place F) := GW.loc ι v v.loc

/-- Localization theorem for the global Weil group. -/
class WeilLocalization : Prop where
  exists_loc {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) (v : Place F)
    (f : ClosureHom F v.Comp) (h : f.base = algebraMap F v.Comp) :
    ∃ l, IsWeilLocalization ι v f l
  conjugate {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F} {v : Place F}
    {f : ClosureHom F v.Comp} {l l' : LocalWeil v.Comp →ₜ* GW ι}
    (hl : IsWeilLocalization ι v f l) (hl' : IsWeilLocalization ι v f l') :
    ∃ z, ZF.gal _ ι z = 1 ∧ ∀ w, l w = z * l' w * z⁻¹
  time_localization {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F} {v : Place F}
    {f : ClosureHom F v.Comp} {l : LocalWeil v.Comp →ₜ* GW ι}
    (hl : IsWeilLocalization ι v f l) (w : LocalWeil v.Comp) :
    (l w).1 = LocalWeil.ntime _ w

variable {P : ClassFamily K} {ι : ClosureHom ℚ F} {v : Place F}
    {f : ClosureHom F v.Comp} {l : LocalWeil v.Comp →ₜ* ZF K ι}

/-- Localization restricts to one for the extension field. -/
theorem ClassFamily.IsLoc.restrict (hl : P.IsLoc ι v f l)
    {ι' : ClosureHom ℚ E} (a : MotionArc K ι ι') (v' : Place E)
    (f' : ClosureHom E v'.Comp) (hf' : f'.base = algebraMap E v'.Comp)
    (g : ClosureHom v.Comp v'.Comp) (hg : Continuous g.base)
    (h : g.comp f = f'.comp a.f) :
    ∃ l', P.IsLoc ι' v' f' l' ∧ ∀ w, a.map (l' w) = l (LocalWeil.map g hg w) := by
  have he (w) : ZF.gal K ι (l (LocalWeil.map g hg w)) =
      a.f.galMap (f'.galMap (LocalWeil.toGalois _ w)) := by
    rw [hl.gal, LocalWeil.toGalois_map, ← ClosureHom.comp_galMap_apply, h,
      ClosureHom.comp_galMap_apply]
  let l' := ContinuousMonoidHom.liftAlong a.map (l.comp (LocalWeil.map g hg))
    a.map_isOpenEmbedding.isEmbedding
    (by rintro _ ⟨w, rfl⟩; exact (a.mem_range_map _).mpr ⟨_, (he w).symm⟩)
  have e (w) : a.map (l' w) = l (LocalWeil.map g hg w) :=
    ContinuousMonoidHom.liftAlong_apply ..
  refine ⟨l', ⟨hf', fun w => ?_, ?_⟩, e⟩
  · apply a.f.injective_galMap a.f.finite
    rw [← a.gal_map, e, he]
  · intro L _ _ ι'' b v'' f'' hf'' g' hg' h' w x hx
    refine hl.square (b.comp a) v'' f'' hf'' (g'.comp g) (hg'.comp hg) ?_ w x ?_
    · rw [MotionArc.comp_f, ClosureHom.comp_assoc, h, ← ClosureHom.comp_assoc, h',
        ClosureHom.comp_assoc]
    · rw [MotionArc.comp_map, ContinuousMonoidHom.coe_comp, Function.comp_apply,
        hx, e, LocalWeil.map_comp_apply]

theorem ClassFamily.IsLoc.cl_apply (hl : P.IsLoc ι v f l) (w) :
    P.cl ι (l w) = IdeleClass.single v (LocalWeil.classArith _ w) :=
  hl.square (.id K ι) v f hl.base (.id _) continuous_id rfl w _ (by simp)

/-- Change of embedding by Galois: conjugate the localization. -/
theorem ClassFamily.IsLoc.exists_conj (hl : P.IsLoc ι v f l) (z : ZF K ι) :
    ∃ l', P.IsLoc ι v (f.comp (.auto (ZF.gal K ι z))) l' ∧
      ∀ w, l w = z * l' w * z⁻¹ := by
  let a : MotionArc K ι ι := {
    f := .auto (ZF.gal K ι z)⁻¹
    k := z.2
    eq := by
      rw [ClosureHom.auto_comp, map_inv, ZF.galMap_gal, ClosureHom.comp_assoc,
        ← ClosureHom.auto_mul]
      change ι.comp (.auto ((GalCompact.gal K z.2)⁻¹ * _)) = _
      rw [inv_mul_cancel, ClosureHom.auto_one, ClosureHom.comp_id] }
  obtain ⟨l', hl', e⟩ := hl.restrict a v (f.comp (.auto (ZF.gal K ι z))) hl.base
    (.id _) continuous_id (by
      dsimp [a]
      rw [ClosureHom.comp_assoc, ← ClosureHom.auto_mul, mul_inv_cancel]; rfl)
  refine ⟨l', hl', fun w => ?_⟩
  have hh : a.map (l' w) = z * l' w * z⁻¹ := Prod.ext (by simp) (Subtype.ext (by
    simp [a]))
  simpa [hh] using (e w).symm

theorem ClassFamily.IsLoc.of_conj (hl : P.IsLoc ι v f l) (z : ZF K ι)
    {l' : LocalWeil v.Comp →ₜ* ZF K ι}
    (e : ∀ w, l w = z * l' w * z⁻¹) :
    P.IsLoc ι v (f.comp (.auto (ZF.gal K ι z))) l' := by
  obtain ⟨m, hm, he⟩ := hl.exists_conj z
  have : m = l' := DFunLike.ext _ _ fun w =>
    mul_left_cancel (mul_right_cancel ((he w).symm.trans (e w)))
  rwa [← this]

end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands

open WeilLocalization GW

variable {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    {v : Place F} {f : ClosureHom F v.Comp} {l : LocalWeil v.Comp →ₜ* GW ι}

theorem IsWeilLocalization.classArith_apply (hl : IsWeilLocalization ι v f l) (w) :
    classArith ι (l w) = IdeleClass.single v (LocalWeil.classArith _ w) :=
  hl.cl_apply w

theorem IsWeilLocalization.classGeom_apply (hl : IsWeilLocalization ι v f l) (w) :
    classGeom ι (l w) = IdeleClass.single v (LocalWeil.classGeom _ w) := by
  rw [GW.classGeom_apply, hl.classArith_apply, LocalWeil.classGeom_apply, map_inv]

variable [WeilLocalization]

theorem IsWeilLocalization.conjugate_any (hl : IsWeilLocalization ι v f l)
    {f' : ClosureHom F v.Comp} {l' : LocalWeil v.Comp →ₜ* GW ι}
    (hl' : IsWeilLocalization ι v f' l') :
    ∃ z, ∀ w, l w = z * l' w * z⁻¹ := by
  obtain ⟨σ, rfl⟩ := ClosureHom.exists_auto f f' (hl.base.trans hl'.base.symm)
  obtain ⟨z, rfl⟩ := ZF.gal_surjective GlobalWeilCompact ι σ
  obtain ⟨m, hm, e⟩ := hl.exists_conj z
  obtain ⟨y, -, e'⟩ := conjugate hm hl'
  exact ⟨z * y, fun w => by rw [e, e']; group⟩

variable (ι v)

theorem GW.isWeilLocalization_loc (f : ClosureHom F v.Comp)
    (h : f.base = algebraMap F v.Comp) :
    IsWeilLocalization ι v f (loc ι v f) := by
  have e := exists_loc ι v f h
  rw [loc, dite_eq_left e]
  exact e.choose_spec

theorem GW.isWeilLocalization_placeLoc : IsWeilLocalization ι v v.loc (placeLoc ι v) :=
  isWeilLocalization_loc ι v _ rfl

theorem GW.gal_placeLoc (w) :
    ZF.gal _ ι (placeLoc ι v w) = v.loc.galMap (LocalWeil.toGalois _ w) :=
  (isWeilLocalization_placeLoc ι v).gal w

theorem GW.classArith_placeLoc (w) :
    classArith ι (placeLoc ι v w) = IdeleClass.single v (LocalWeil.classArith _ w) :=
  (isWeilLocalization_placeLoc ι v).classArith_apply w

theorem GW.classGeom_placeLoc (w) :
    classGeom ι (placeLoc ι v w) = IdeleClass.single v (LocalWeil.classGeom _ w) :=
  (isWeilLocalization_placeLoc ι v).classGeom_apply w

theorem GW.fst_placeLoc (w) :
    (placeLoc ι v w).1 = LocalWeil.ntime _ w :=
  time_localization (isWeilLocalization_placeLoc ι v) w

end OAI.NumberTheory.Langlands
