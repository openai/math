module

public import OAI.NumberTheory.Transcendence.Geo.Topos.Defs
public import Mathlib.CategoryTheory.MorphismProperty.Limits

/-!
# The point-tested site of a class of arrows

This is a common infrastructure for the étale site and the valuation-pair
site used in primitive comparison. The input is a category with pullbacks, a
class of arrows and a family of "points" represented by test objects. Each
object then supports a site whose charts are the specified arrows into that
object and whose points are maps from test objects. We describe the site
and the geometric maps induced by morphisms.

This file defines the sites and points. Subsequent files develop their API.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory CategoryTheory.Limits

universe u

variable {C : Type u} [Category.{0} C]

variable {ι : Type u} {Z : ι → C} {X : C} {P : MorphismProperty C}

/-- A point in `X` sampled by a test object. -/
structure OverPoint (Z : ι → C) (X : C) where
  idx : ι
  hom : Z idx ⟶ X


/-- Lightweight equivalent of `P.Over ⊤ X`, avoiding semireducible type
equalities. -/
structure OverChart (P : MorphismProperty C) (X : C) where
  left : C
  hom : left ⟶ X
  prop : P hom

namespace OverChart

/-- Arrows in `OverChart`. -/
@[ext] structure Hom (U V : OverChart P X) where
  left : U.left ⟶ V.left
  w : left ≫ V.hom = U.hom

instance : Category (OverChart P X) where
  Hom := Hom
  id U := ⟨𝟙 _, Category.id_comp _⟩
  comp f g := ⟨f.left ≫ g.left, by rw [Category.assoc, g.w, f.w]⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc ..)

@[simp] theorem id_left (U : OverChart P X) : Hom.left (𝟙 U) = 𝟙 _ := rfl

@[simp] theorem comp_left {U V W : OverChart P X} (f : U ⟶ V) (g : V ⟶ W) :
    (f ≫ g).left = f.left ≫ g.left := rfl

@[ext] theorem ext {U V : OverChart P X} (f g : U ⟶ V) (h : f.left = g.left) : f = g :=
  Hom.ext h

attribute [reassoc (attr := simp)] Hom.w

end OverChart

namespace OverPoint

/-- Apply a morphism. -/
@[simps]
abbrev push {Y : C} (p : OverPoint Z X) (f : X ⟶ Y) : OverPoint Z Y :=
  ⟨p.idx, p.hom ≫ f⟩

@[simp] theorem push_id (p : OverPoint Z X) : p.push (𝟙 _) = p := by
  simp [push]

@[simp] theorem push_comp (p : OverPoint Z X) {Y W : C} (f : X ⟶ Y) (g : Y ⟶ W) :
    p.push (f ≫ g) = (p.push f).push g := by
  simp [push]

/-- Lifts to another object. -/
@[ext] structure Lift {Y : C} (p : OverPoint Z X) (f : Y ⟶ X) where
  hom : Z p.idx ⟶ Y
  fac : hom ≫ f = p.hom

attribute [reassoc (attr := simp)] Lift.fac

/-- Comparison along a map of charts. -/
def Lift.res {p : OverPoint Z X} {U V : OverChart P X} (x : p.Lift U.hom) (f : U ⟶ V) :
    p.Lift V.hom :=
  ⟨x.hom ≫ f.left, by simp⟩

end OverPoint

variable [HasPullbacks C] [P.IsMultiplicative] [P.IsStableUnderBaseChange]
    [P.HasOfPostcompProperty P]

/-- Equalizing an arrow pair on a pointed chart. -/
theorem OverPoint.refineEqual {U V : OverChart P X} (f g : U ⟶ V) {p : OverPoint Z X}
    (x : p.Lift U.hom) (h : x.res f = x.res g) :
    ∃ (W : OverChart P X) (z : p.Lift W.hom) (i : W ⟶ U),
      z.res i = x ∧ i ≫ f = i ≫ g := by
  let d : _ ⟶ pullback V.hom V.hom := pullback.lift (𝟙 _) (𝟙 _) rfl
  have hd : P d := by
    apply P.of_postcomp (W' := P) d (pullback.fst _ _)
      (MorphismProperty.pullback_fst _ _ V.prop)
    simpa [d, pullback.lift_fst] using P.id_mem V.left
  let a := pullback.lift f.left g.left (f.w.trans g.w.symm)
  let W : OverChart P X :=
    ⟨_, pullback.fst a d ≫ U.hom,
      P.comp_mem _ _ (MorphismProperty.pullback_fst _ _ hd) U.prop⟩
  let i : W ⟶ U := ⟨pullback.fst a d, rfl⟩
  have hx : x.hom ≫ a = (x.hom ≫ f.left) ≫ d := by
    apply pullback.hom_ext
    · simp [a,d, pullback.lift_fst]
    · simp [a,d, pullback.lift_snd]
      exact congrArg OverPoint.Lift.hom h.symm
  refine ⟨W, ⟨pullback.lift _ _ hx,
    by simp [W, pullback.lift_fst_assoc]⟩, i, OverPoint.Lift.ext (pullback.lift_fst ..), OverChart.ext _ _ ?_⟩
  change pullback.fst a d ≫ f.left = _ ≫ g.left
  trans pullback.snd a d
  · simpa [a,d,pullback.lift_fst] using
      (pullback.condition_assoc (f := a) (g := d) (pullback.fst _ _))
  · symm
    simpa [a,d,pullback.lift_snd] using
      (pullback.condition_assoc (f := a) (g := d) (pullback.snd _ _))

/-- The site of `P`-objects over `X`, tested on points `Z`.

Chart data are `U.left`, `U.hom`, `U.prop`. Chart morphisms have fields `left`,
`w`. Points are a pair `⟨idx,hom⟩`, i.e. a map from one of the test objects.
Point fibers are structures of lift maps.
-/
abbrev OverSite (P : MorphismProperty C) [P.IsMultiplicative] [P.IsStableUnderBaseChange]
    [P.HasOfPostcompProperty P] (Z : ι → C) (X : C) : Site where
  Obj := OverChart P X
  pt := OverPoint Z X
  ptOver U p := p.Lift U.hom
  map f _ x := x.res f
  map_id _ _ := OverPoint.Lift.ext (Category.comp_id _)
  map_comp f g _ _ := OverPoint.Lift.ext (Category.assoc _ f.left g.left).symm
  inhabited p := ⟨⟨X, 𝟙 _, P.id_mem _⟩, ⟨⟨p.hom, Category.comp_id _⟩⟩⟩
  refine_pair {p U V} x y := by
    let W : OverChart P X :=
      ⟨_, pullback.fst U.hom V.hom ≫ U.hom,
        P.comp_mem _ _ (MorphismProperty.pullback_fst _ _ V.prop) U.prop⟩
    exact ⟨W, ⟨pullback.lift x.hom y.hom (x.fac.trans y.fac.symm), by simp [W, pullback.lift_fst_assoc]⟩,
      ⟨pullback.fst .., rfl⟩, ⟨pullback.snd .., pullback.condition.symm⟩,
      OverPoint.Lift.ext (pullback.lift_fst ..), OverPoint.Lift.ext (pullback.lift_snd ..)⟩
  refine_eq f g _ x h := OverPoint.refineEqual f g x h

end OAI.NumberTheory.Transcendence
