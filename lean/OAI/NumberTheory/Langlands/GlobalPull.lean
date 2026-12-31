module

public import OAI.NumberTheory.Langlands.Hom
public import OAI.NumberTheory.Langlands.GlobalBasic

import OAI.NumberTheory.Langlands.MotionIndex

/-!
# Pullback of Weil class maps

Along a morphism over Galois.
-/

public section
noncomputable section

open OAI.GroupTheory.Langlands

namespace OAI.NumberTheory.Langlands.MotionHom

variable {K L : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [Group L] [TopologicalSpace L] [GalCompact L]
    {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    {ι : ClosureHom ℚ F} {ι' : ClosureHom ℚ E}

theorem ver_homF (P : MotionHom K L) (a : MotionArc K ι ι')
    {A : Type*} [CommGroup A] (χ : ZF L ι' →* A) (x : ZF K ι) :
    ver a.map.toMonoidHom (χ.comp (P.homF ι').toMonoidHom) x =
      ver (P.arc a).map.toMonoidHom χ (P.homF ι x) := by
  refine (ver_natural _ χ _ (P.homF ι).toMonoidHom _
    (P.arc a).map_injective a.map_injective (P.homF_map a) ?_ ?_ x).symm
  · intro x h
    apply (a.mem_range_map x).mpr
    rw [← P.gal_homF]
    exact ((P.arc a).mem_range_map _).mp h
  · rw [a.index_map, (P.arc a).index_map]
    rfl

open GW GlobalWeilLaws

variable (P : MotionHom K GlobalWeilCompact)

/-- Picard map from a given map to the global Weil group. -/
@[expose] def pullWeil (ι : ClosureHom ℚ F) : ZF K ι →ₜ* IdeleClass F :=
  (classArith ι).comp (P.homF ι)

theorem pullWeil_apply (ι : ClosureHom ℚ F) (x : ZF K ι) :
    P.pullWeil ι x = classArith ι (P.homF ι x) := rfl

variable [GlobalWeilLaws]

theorem pullWeil_map (a : MotionArc K ι ι') (x : ZF K ι') :
    P.pullWeil ι (a.map x) = IdeleClass.norm a.f.base (P.pullWeil ι' x) := by
  rw [pullWeil_apply, homF_map, classArith_map]
  rfl

theorem ver_pullWeil (a : MotionArc K ι ι') (x : ZF K ι) :
    ver a.map.toMonoidHom (P.pullWeil ι').toMonoidHom x =
      IdeleClass.map a.f.base (P.pullWeil ι x) :=
  (P.ver_homF a (classArith ι').toMonoidHom x).trans (ver_classArith _ _)

variable (ι)

theorem artGlobal_pullWeil (x : ZF K ι) :
    artGlobal F (P.pullWeil ι x) = TopAb.mk _ (ZF.gal K ι x) := by
  rw [pullWeil_apply, artGlobal_classArith, gal_homF]

theorem pullWeil_surjective (h : Function.Surjective P.hom) :
    Function.Surjective (P.pullWeil ι) :=
  (surjective_classArith ι).comp (P.homF_surjective ι h)

theorem time_pullWeil (x : ZF K ι) :
    IdeleClass.time F (P.pullWeil ι x) = (P.hom (ZF.subtype K ι x)).1 := by
  rw [pullWeil_apply, time_classArith, ← subtype_homF]
  rfl

end OAI.NumberTheory.Langlands.MotionHom

namespace OAI.NumberTheory.Langlands

open RepresentationTheory.Langlands

/-- Useful for computing class maps on central elements. -/
theorem ver_central {G H A : Type*} [Group G] [Group H] [CommGroup A]
    (f : H →* G) (χ : H →* A) (hf : Function.Injective f) [f.range.FiniteIndex]
    (x : H) (hx : ∀ g : G, g * f x = f x * g) :
    ver f χ (f x) = χ x ^ f.range.index := by
  let := Fintype.ofFinite (G ⧸ f.range)
  let s : CosetSection f := default
  rw [ver_eval f _ hf _ s _ (fun _ => x) (fun i => ⟨i, hx _⟩),
    Subgroup.index_eq_card, Nat.card_eq_fintype_card, Finset.prod_const, Finset.card_univ]
  simp

end OAI.NumberTheory.Langlands
