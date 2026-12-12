module

public import OAI.NumberTheory.Transcendence.ToposInterop.AbelianSheaves
public import Mathlib.CategoryTheory.Sites.Point.Conservative

/-!
# Points and fibers

Our points give a conservative family in the sense of Mathlib.
Identification of our stalks with Mathlib fibers, normalized by
section-to-germ maps (so also applicable when lifting universes).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory Opposite
open CategoryTheory.GrothendieckTopology
open scoped ToposInterop

universe u v

namespace Site

variable (S : Site.{u})

@[implicit_reducible]
def fiberUp (p : S.pt) : S.Obj ⥤ Type v where
  obj U := ULift (S.ptOver U p)
  map f := ↾(fun x => ⟨S.map f p x.down⟩)
  map_id _ := by ext; exact S.map_id ..
  map_comp _ _ := by ext; exact S.map_comp ..

instance (p : S.pt) : IsCofiltered (S.fiberUp p).Elements where
  nonempty := by
    obtain ⟨U, y⟩ := S.inhabited p
    exact ⟨(S.fiberUp p).elementsMk U ⟨y.some⟩⟩
  cone_objs X Y := by
    obtain ⟨W,z,f,g,h,k⟩ := S.refine_pair X.2.down Y.2.down
    exact ⟨(S.fiberUp p).elementsMk W ⟨z⟩, ⟨f,ULift.ext _ _ h⟩, ⟨g,ULift.ext _ _ k⟩, trivial⟩
  cone_maps X Y f g := by
    obtain ⟨W,z,i,h,k⟩ := S.refine_eq f.1 g.1 X.2.down (congrArg ULift.down (f.2.trans g.2.symm))
    exact ⟨(S.fiberUp p).elementsMk W ⟨z⟩, ⟨i,ULift.ext _ _ h⟩, by ext; exact k⟩

variable {J : GrothendieckTopology S.Obj} (h : S.topology = J)

@[implicit_reducible]
def toPoint (h : S.topology = J) (p : S.pt) : Point.{max u v} J where
  fiber := S.fiberUp p
  initiallySmall := by apply initiallySmall_of_essentiallySmall
  jointly_surjective _ hr x := by
    rw [← h, S.mem_topology_iff] at hr
    obtain ⟨V,y,f,e,hf⟩ := hr p x.down
    exact ⟨V,f,hf,⟨y⟩,ULift.ext _ _ e⟩

def pointFamily (h : S.topology = J) : ObjectProperty (Point.{max u v} J) :=
  fun Φ => Φ ∈ Set.range (S.toPoint h)

theorem conservative_pointFamily : (S.pointFamily h).IsConservativeFamilyOfPoints := by
  apply ObjectProperty.IsConservativeFamilyOfPoints.mk'
  intro U R k
  rw [← h, S.mem_topology_iff]
  intro p x
  obtain ⟨V,f,hf,y,e⟩ := k ⟨S.toPoint h p, p, rfl⟩ ⟨x⟩
  exact ⟨V,y.down,f,congrArg ULift.down e,hf⟩

theorem jointIso_point_Type : JointlyReflectIsomorphisms
    (fun p => (toPoint.{u,v} S h p).sheafFiber (A := Type (max u v))) where
  isIso f hf := by
    rw [(conservative_pointFamily.{u,v} S h).jointlyReflectIsomorphisms_type.isIso_iff]
    rintro ⟨_,p,rfl⟩
    exact hf p

theorem jointIso_point_Ab : JointlyReflectIsomorphisms
    (fun p => (toPoint.{u,v} S h p).sheafFiber (A := AddCommGrpCat.{max u v})) where
  isIso f hf := by
    rw [((conservative_pointFamily.{u,v} S h).jointlyReflectIsomorphisms _).isIso_iff]
    rintro ⟨_,p,rfl⟩
    exact hf p

end Site

variable {S : Site.{u}} {J : GrothendieckTopology S.Obj}

theorem Sheets.bijective_of_eval
    {A : S.pt → Type*} (a : Sheets A) {p : S.pt}
    {Z : Type*} (f : A p → Z)
    (surj : ∀ z, ∃ (U : S.Obj) (x : S.ptOver U p) (s : a.Sec U), f (s p x) = z)
    (inj : ∀ (U : S.Obj) (x : S.ptOver U p) (s t : a.Sec U),
      f (s p x) = f (t p x) → s p x = t p x) :
    Function.Bijective f := by
  constructor
  · intro v w h
    obtain ⟨U,x,s,rfl⟩ := a.exists_sec v
    obtain ⟨V,y,i,rfl,t,rfl⟩ := a.exists_sec_over x w
    exact inj V y (s.res i) t h
  · intro z
    obtain ⟨_,_,_,e⟩ := surj z
    exact ⟨_,e⟩

namespace Sh

variable (A : Sh.{u,v} S) (h : S.topology = J) (p : S.pt)

def toFiber : A p → (Site.toPoint.{u,v} S h p).presheafFiber.obj A.presheaf :=
  Sheets.secLift (a := A.sheets)
    (fun U x => (Site.toPoint.{u,v} S h p).toPresheafFiber U ⟨x⟩ A.presheaf)
    (fun _ _ i y s => (Site.toPoint.{u,v} S h p).toPresheafFiber_w_apply i ⟨y⟩ A.presheaf s)

theorem toFiber_eval {U : S.Obj} (x : S.ptOver U p) (s : A.sheets.Sec U) :
    A.toFiber h p (s p x) =
      (Site.toPoint.{u,v} S h p).toPresheafFiber U ⟨x⟩ A.presheaf s := by
  unfold toFiber
  exact Sheets.secLift_app _ _ x s

theorem bijective_toFiber : Function.Bijective (A.toFiber h p) := by
  refine A.sheets.bijective_of_eval _ (fun z => ?_) ?_
  · obtain ⟨U,⟨x⟩,s,rfl⟩ := (Site.toPoint.{u,v} S h p).toPresheafFiber_jointly_surjective
      (P := A.presheaf) z
    exact ⟨U,x,s,toFiber_eval ..⟩
  · intro U x s t e
    rw [toFiber_eval, toFiber_eval, Point.toPresheafFiber_eq_iff'] at e
    obtain ⟨V,i,⟨y⟩,he,e⟩ := e
    obtain rfl : S.map i p y = x := congrArg ULift.down he
    exact congrArg (fun a : A.sheets.Sec V => a p y) e

theorem naturality_toFiber {A B : Sh.{u,v} S} (f : A.Hom B) (a : A p) :
    B.toFiber h p (f.app p a) =
      (Site.toPoint.{u,v} S h p).presheafFiber.map (onPresheaf f) (A.toFiber h p a) := by
  obtain ⟨U,x,s,rfl⟩ := A.sheets.exists_sec a
  rw [toFiber_eval, Point.toPresheafFiber_naturality_apply]
  exact B.toFiber_eval h p x ((onPresheaf f).app _ s)

@[implicit_reducible]
def stalkFunctor : Sh.{u,v} S ⥤ Type v where
  obj B := B p
  map f := ↾(f.app p)
  map_id _ := rfl
  map_comp _ _ := rfl

def stalkFunctorIso :
    stalkFunctor.{u,max u v} p ≅
      S.shFunctor h ⋙ (Site.toPoint.{u,v} S h p).sheafFiber :=
  NatIso.ofComponents
    (fun A => (Equiv.ofBijective _ (A.bijective_toFiber h p)).toIso)
    (fun f => ConcreteCategory.hom_ext _ _ (naturality_toFiber h p f))

end Sh

namespace AbSh

variable (A : AbSh.{u,v} S) (h : S.topology = J) (p : S.pt)

def toFiber : A.stalk p → ((Site.toPoint.{u,v} S h p).presheafFiber.obj A.presheaf : AddCommGrpCat) :=
  Sheets.secLift (a := A.sheets)
    (fun U x => (Site.toPoint.{u,v} S h p).toPresheafFiber U ⟨x⟩ A.presheaf)
    (fun _ _ i y s => (Site.toPoint.{u,v} S h p).toPresheafFiber_w_apply i ⟨y⟩ A.presheaf s)

theorem toFiber_eval {U : S.Obj} (x : S.ptOver U p) (s : A.sheets.Sec U) :
    A.toFiber h p (s p x) =
      (Site.toPoint.{u,v} S h p).toPresheafFiber U ⟨x⟩ A.presheaf s := by
  unfold toFiber
  exact Sheets.secLift_app _ _ x s

theorem bijective_toFiber : Function.Bijective (A.toFiber h p) := by
  refine A.sheets.bijective_of_eval _ (fun z => ?_) ?_
  · obtain ⟨U,⟨x⟩,s,rfl⟩ := (Site.toPoint.{u,v} S h p).toPresheafFiber_jointly_surjective
      (P := A.presheaf) z
    exact ⟨U,x,s,toFiber_eval ..⟩
  · intro U x s t e
    rw [toFiber_eval, toFiber_eval, Point.toPresheafFiber_eq_iff'] at e
    obtain ⟨V,i,⟨y⟩,he,e⟩ := e
    obtain rfl : S.map i p y = x := congrArg ULift.down he
    exact congrArg (fun a : A.sheets.Sec V => a p y) e

def fiberAddEquiv : A.stalk p ≃+
    ((Site.toPoint.{u,v} S h p).presheafFiber.obj A.presheaf : AddCommGrpCat) where
  toEquiv := Equiv.ofBijective _ (A.bijective_toFiber h p)
  map_add' a b := by
    change A.toFiber h p (a + b) = A.toFiber h p a + A.toFiber h p b
    obtain ⟨U,x,s,rfl⟩ := A.sheets.exists_sec a
    obtain ⟨V,y,i,rfl,t,rfl⟩ := A.sheets.exists_sec_over x b
    change A.toFiber h p ((s.res i + t) p y) =
      A.toFiber h p (s.res i p y) + A.toFiber h p (t p y)
    rw [toFiber_eval, toFiber_eval, toFiber_eval]
    exact map_add ((Site.toPoint.{u,v} S h p).toPresheafFiber V ⟨y⟩ A.presheaf).hom _ _

theorem naturality_toFiber {A B : AbSh.{u,v} S} (f : A.Hom B) (a : A.stalk p) :
    B.toFiber h p (f.app p a) =
      (Site.toPoint.{u,v} S h p).presheafFiber.map f.onPresheaf (A.toFiber h p a) := by
  obtain ⟨U,x,s,rfl⟩ := A.sheets.exists_sec a
  rw [toFiber_eval, Point.toPresheafFiber_naturality_apply]
  exact B.toFiber_eval h p x (f.onPresheaf.app _ s)

@[implicit_reducible]
def stalkFunctor : AbSh.{u,v} S ⥤ AddCommGrpCat.{v} where
  obj B := B.stalk p
  map f := AddCommGrpCat.ofHom (f.app p)
  map_id _ := rfl
  map_comp _ _ := rfl

def stalkFunctorIso :
    stalkFunctor.{u,max u v} p ≅
      S.abFunctor h ⋙ (Site.toPoint.{u,v} S h p).sheafFiber :=
  NatIso.ofComponents
    (fun A => (A.fiberAddEquiv h p).toAddCommGrpIso)
    (fun f => ConcreteCategory.hom_ext _ _ (naturality_toFiber h p f))

end AbSh

end OAI.NumberTheory.Transcendence
