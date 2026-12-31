module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck.DeckMap
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Presentation.PresentationSite

/-!
# Action quotient of a presentation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D E : Display k}

namespace Presentation

/-- Strict action on labels. -/
structure Act (P : Presentation D) (G : Type) [Group G] where
  hom (g : G) : P.Hom P
  one (X : D.Test) (x) : (hom 1).app X x = x
  mul (g h) (X) (x) : (hom (g*h)).app X x = (hom g).app X ((hom h).app X x)

namespace Act

variable {P Q : Presentation D} {G H : Type} [Group G] [Group H] (A : P.Act G)

/-- Tagged arrow. -/
@[ext]
structure Arrow (V W : P.site.Test) where
  tag : G
  hom : P.proj.obj V ⟶ P.proj.obj W
  good : P.Matches hom ((A.hom tag).app _ (P.label V)) (P.label W)

/-- Deck quotient. -/
def deck : Deck P.site G where
  Arr := A.Arrow
  unit f := ⟨1, P.proj.map f, by rw [A.one]; exact P.proj_matches f⟩
  comp f g := ⟨g.tag * f.tag, f.hom ≫ g.hom, by
    rw [A.mul]
    exact Matches.comp ((A.hom g.tag).resp _ _ _ f.good) g.good⟩
  id_comp f := Arrow.ext (mul_one _) (Category.id_comp _)
  comp_id f := Arrow.ext (one_mul _) (Category.comp_id _)
  assoc _ _ _ := Arrow.ext (mul_assoc ..).symm (Category.assoc ..)
  unit_comp _ _ := Arrow.ext (one_mul _).symm rfl
  proj f := baseMap (X := P.proj.obj _) (Y := P.proj.obj _) f.hom
  proj_unit _ := rfl
  proj_comp _ _ := baseMap_comp ..
  tag' f := f.tag
  tag_unit' _ := rfl
  tag_comp' _ _ := rfl
  injective h := P.hom_ext (congrArg Arrow.hom h)
  lift f e := by
    have h := f.good
    rw [e, A.one] at h
    exact ⟨P.arr _ h, Arrow.ext e.symm rfl⟩
  move g := (A.hom g).siteMap
  shift' g V := ⟨g, 𝟙 _, P.matches_refl _⟩
  iso' g V := by
    refine ⟨⟨g⁻¹, 𝟙 _, ?_⟩,
      Arrow.ext (inv_mul_cancel _) (Category.id_comp _),
      Arrow.ext (mul_inv_cancel _) (Category.id_comp _)⟩
    change P.Matches (𝟙 (P.proj.obj V))
      ((A.hom g⁻¹).app _ ((A.hom g).app _ (P.label V))) _
    rw [← A.mul, inv_mul_cancel, A.one]
    exact P.matches_refl _
  tag_shift' _ _ := rfl
  proj_shift _ _ := baseMap_id _
  natural' g _ _ f :=
    Arrow.ext ((mul_one g).trans (one_mul _).symm)
      ((Category.comp_id (P.proj.map f)).trans (Category.id_comp _).symm)

/-- Forget labels and tag. -/
abbrev proj : DisplayMap A.deck.quot D where
  data V := P.proj.data (A.deck.up V)
  map' f := Arrow.hom f
  map_id' _ := rfl
  map_comp' _ _ := rfl
  base_map' _ := rfl

instance : IsSiteMap A.proj :=
  A.deck.isSiteMap _ (fun f _ h => (P.cartesian_iff f).mp h)

/-- Label at an object in quotient. -/
abbrev label (X : A.deck.quot.Test) : P.val (A.proj.obj X) :=
  P.label (A.deck.up X)


variable {V W : A.deck.quot.Test}

theorem matches_tag (f : V ⟶ W) :
    P.Matches (A.proj.map f) ((A.hom (A.deck.tag f)).app _ (A.label V)) (A.label W) :=
  Arrow.good f

/-- Arrow constructor. -/
def arr (g : G) (f : A.proj.obj V ⟶ A.proj.obj W)
    (h : P.Matches f ((A.hom g).app _ (A.label V)) (A.label W)) : V ⟶ W :=
  (⟨g,f,h⟩ : A.Arrow (A.deck.up V) (A.deck.up W))

theorem hom_ext {f g : V ⟶ W}
    (t : A.deck.tag f = A.deck.tag g) (h : A.proj.map f = A.proj.map g) : f = g :=
  Arrow.ext t h

/-- Quotient map induced by an equivariant map of presentations. -/
def map (B : Q.Act H) (ψ : G →* H) (s : P.Hom Q)
    (e : ∀ g X x, (B.hom (ψ g)).app X (s.app X x) = s.app X ((A.hom g).app X x)) :
    DisplayMap A.deck.quot B.deck.quot where
  data V := s.siteMap.data (A.deck.up V)
  map' {V W} f := B.arr (ψ (A.deck.tag f)) (A.proj.map f) (by
    change Q.Matches (A.proj.map f)
      ((B.hom _).app _ (s.app _ (A.label V))) (s.app _ (A.label W))
    rw [e]
    exact s.resp _ _ _ (A.matches_tag f))
  map_id' V := B.hom_ext (ψ.map_one) rfl
  map_comp' f g := B.hom_ext (ψ.map_mul _ _) rfl
  base_map' _ := rfl


variable (B : Q.Act H) (ψ : G →* H) (s : P.Hom Q)
    (e : ∀ g X x, (B.hom (ψ g)).app X (s.app X x) = s.app X ((A.hom g).app X x))

theorem map_incl {V W : P.site.Test} (f : V ⟶ W) :
    (A.map B ψ s e).map (A.deck.incl.map f) =
      B.deck.incl.map (s.siteMap.map f) :=
  B.hom_ext ψ.map_one rfl

instance : IsSiteMap (A.map B ψ s e) := by
  refine A.deck.isSiteMap _ (fun f _ h => ?_)
  rw [map_incl]
  exact B.deck.cartesian_incl ((Q.cartesian_iff _).mpr ((P.cartesian_iff f).mp h))

end Act
end Presentation

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
