module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Slice
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.DisplayMap.RestrictSh

/-!
Two compatibilities of the slice model with the ordinary slice category:
substitution-pullback along a map of presentations; restriction of sites.
Both on the nose on fibers up to the indicated natural isomorphisms.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory
open Sites

open Limits Opposite
variable {k : Type} [CommRing k]
variable {D E : Display k} [IsSite D] [IsSite E]

omit [IsSite D] in
private lemma apcon {A B C T : D.Sh} {a : A ⟶ B} {b : B ⟶ T}
    {c : A ⟶ C} {d : C ⟶ T} (h : a ≫ b = c ≫ d) (X) (x : SAt A.obj X) :
    asec b.hom X (asec a.hom X x) = asec d.hom X (asec c.hom X x) :=
  congrArg (fun (u : A ⟶ T) => asec u.hom X x) h

namespace Presentation.Hom
variable {P Q : Presentation D} (f : P.Hom Q)

def back (A : Over Q.sheaf) :
    P.slice.obj ((Over.pullback f.map).obj A) ⟶
      f.siteMap.restrictSh.obj (Q.slice.obj A) where
  hom := mkAsec
    (fun X x => ⟨asec (pullback.fst A.hom f.map).hom (P.proj.obj X) x.val, by
      let e : asec (pullback.snd A.hom f.map).hom (P.proj.obj X) x.val = P.η (P.label X) :=
        x.property
      exact (apcon pullback.condition _ x.val).trans
        ((congrArg _ e).trans (f.map_η (P.label X)))⟩)
    (fun _ _ g x => Subtype.ext
      (rsec_asec (pullback.fst A.hom f.map).hom (P.proj.map g) x.val))

instance (A : Over Q.sheaf) : IsIso (f.back A) := by
  suffices IsIso ((sheafToPresheaf ..).map (f.back A)) from
    isIso_of_reflects_iso _ (sheafToPresheaf _ _)
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨X⟩
  rw [ConcreteCategory.isIso_iff_bijective]
  let u := sheafToPresheaf D.J (Type 1) ⋙ (evaluation _ _).obj (op (P.proj.obj X))
  have h := (IsPullback.of_hasPullback A.hom f.map).map u
  constructor
  · intro x y e
    exact Subtype.ext (Types.ext_of_isPullback h (congrArg Subtype.val e)
      (x.property.trans y.property.symm))
  · intro y
    obtain ⟨x,hx,hx'⟩ := Types.exists_of_isPullback h y.val (P.η (P.label X))
      (y.property.trans (f.map_η _).symm)
    exact ⟨⟨x,hx'⟩,Subtype.ext hx⟩

def slicePullback : Over.pullback f.map ⋙ P.slice ≅ Q.slice ⋙ f.siteMap.restrictSh :=
  NatIso.ofComponents (fun A => (asIso (f.back A) : P.slice.obj _ ≅ f.siteMap.restrictSh.obj _)) (by
    intro A B g
    ext X x
    apply Subtype.ext
    exact apcon (a := ((Over.pullback f.map).map g).left)
      (b := pullback.fst B.hom f.map) (c := pullback.fst A.hom f.map)
      (d := g.left) (pullback.lift_fst ..) _ x.val)

end Presentation.Hom

namespace Presentation
variable (Q : Presentation E) (F : DisplayMap D E) [IsSiteMap F]

def recode : Presentation D where
  val X := Q.val (F.obj X)
  map f := Q.map (F.map f)
  map_id _ := by rw [F.map_id,Q.map_id]
  map_comp _ _ _ := by rw [F.map_comp,Q.map_comp]
  rel X := Q.rel (F.obj X)
  equiv _ := Q.equiv _
  stable f := Q.stable (F.map f)

abbrev recodeSite : DisplayMap (Q.recode F).site Q.site :=
  Q.lift ((Q.recode F).proj.comp F) (Q.recode F).label (fun f => (Q.recode F).proj_matches f)

def recodeIso : (Q.recode F).sheaf ≅ F.restrictSh.obj Q.sheaf :=
  (F.functor.pushforwardContinuousSheafificationCompatibility _ D.J E.J).app Q.quot

lemma recode_η {X} (x : (Q.recode F).val X) :
    asec (Q.recodeIso F).hom.hom X ((Q.recode F).η x) = Q.η (X := F.obj X) x :=
  congrArg (fun (t : F.functor.op ⋙ Q.quot ⟶ F.functor.op ⋙ Q.sheaf.obj) =>
    asec t X (Quotient.mk (Q.setoid (F.obj X)) x)) (F.toSheafify_sheafifyIso Q.quot)

lemma fiber_recode (X : (Q.recode F).site.Test) (A : Over Q.sheaf)
    (x : SAt A.left.obj (F.obj ((Q.recode F).proj.obj X))) :
    Elem.out ((Over.post F.restrictSh ⋙ Over.map (Q.recodeIso F).inv).obj A) _ x =
      (Q.recode F).η ((Q.recode F).label X) ↔
    Elem.out A _ x = Q.η (Q.label ((Q.recodeSite F).obj X)) := by
  let T := (Q.recode F).proj.obj X
  let u := sheafToPresheaf D.J (Type 1) ⋙ (evaluation _ _).obj (op T)

  let e := (u.mapIso (Q.recodeIso F)).toEquiv
  change e.symm (Elem.out A (F.obj T) x) = _ ↔ _
  erw [Equiv.symm_apply_eq]
  exact iff_of_eq (congrArg _ (Q.recode_η F _))

set_option backward.isDefEq.respectTransparency.types false in
def fiberIso (A : Over Q.sheaf) :
    (Over.post F.restrictSh ⋙ Over.map (Q.recodeIso F).inv ⋙ (Q.recode F).slice).obj A ≅
      (Q.slice ⋙ (Q.recodeSite F).restrictSh).obj A where
  hom := ⟨mkAsec (fun X x => ⟨x.val,(Q.fiber_recode F X A _).mp x.property⟩)
    (fun _ _ _ _ => rfl)⟩
  inv := ⟨mkAsec (fun X x => ⟨x.val,(Q.fiber_recode F X A _).mpr x.property⟩)
    (fun _ _ _ _ => rfl)⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

set_option backward.isDefEq.respectTransparency.types false in
def sliceRecode :
    Over.post F.restrictSh ⋙ Over.map (Q.recodeIso F).inv ⋙ (Q.recode F).slice ≅
      Q.slice ⋙ (Q.recodeSite F).restrictSh :=
  NatIso.ofComponents (Q.fiberIso F) (fun _ => rfl)

end Presentation
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
