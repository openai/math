module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.CategoryAPI
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Coherent
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.MapData
public import OAI.NumberTheory.Transcendence.Eff.RingHom

/-! # Specifications: effective schemes

The core interface for search over schemes. Inputs always include
appropriate enumerable-ring data (`ERING`) and scheme data (`ESCH`).

* `SchAPI` gives enumeration of displayed schemes and Hom-sets;
  composition, semideciding equality, products, base change, etc.
* For isomorphisms use the generic `CatAPI`.
* Interactions with `Sp`.
* Efficiency here only means computability (no complexity bounds!).

Further geometry/effectiveness interfaces are in later modules.

## Base change

Between a scheme over R and one over S there are often morphisms
*f* lying over a known map on bases *u*. We can use `mapData X Y f`
for data of *f*. It's the same format as `getE` for a morphism of
`SchFT` (same base). If *a* is cartesian, `getE a` for `a : Cart u X Y`.

These don't include data for *u*: that's a separate input
`getE u` (`u : Sp R ⟶ Sp S`).
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective

/-! ## Spectra -/

local macro "RS " Rs:ident+ ", " t:term : term => do
  Rs.foldrM (init := t) fun R t =>
    `(ALL ($R:ident : Type) [CommRing $R] [ERep $R], $t)

namespace SpecEff

@[effect] lemma sp_pre :
    Can (RS R S, INPUT u : Sp R ⟶ Sp S, getE (Sp.pre u)) := by
  eff_intro _ _ _ _ _ _ (u, h)
  eff_apply h

@[effect] lemma sp_map :
    Can (RS R S, INPUT φ : R →+* S, getE (Sp.map φ)) := by
  eff_intro _ _ _ _ _ _ φ
  eff_change getE (Sp.pre (Sp.map φ))
  rw [Sp.pre_map]
  eff

@[effect] lemma sp_id :
    Can (RS R, getE (𝟙 (Sp R))) := by
  eff_intro _ _ _
  rw [← Sp.map_id]
  eff

@[effect] lemma sp_comp :
    Can (RS R S T, INPUT (u : Sp R ⟶ Sp S) (v : Sp S ⟶ Sp T), getE (u ≫ v)) := by
  eff_intro _ _ _ _ _ _ _ _ _ u v
  eff_via Sp.map ((Sp.pre u).comp (Sp.pre v))
  · eff
  · rw [Sp.map_comp, Sp.map_pre, Sp.map_pre]

@[effect] lemma sp_pt :
    Can (RS R S, INPUT φ : R →+* S, getE (Sp.pt φ).hom) := by
  eff_intro _ _ _ _ _ _ φ
  eff_change getE (Sp.map φ)
  eff

@[effect] lemma sp_toRingHom :
    Can (RS R S, ALL s : (Sp R).pt S, getE s.hom ⟶ₑ getE s.toRingHom) := by
  eff_intro _ _ _ _ _ _ _ h
  eff_apply h

@[effect] lemma sp_pt_map :
    Can (RS R S T, ALL s : (Sp R).pt S, getE s.hom ⟶ₑ
      INPUT φ : S →+* T, getE (s.map φ).hom) := by
  eff_intro _ _ _ _ _ _ _ _ _ s _ φ
  eff_change getE (Sp.map φ ≫ s.hom)
  eff

@[effect] lemma sp_pt_pt :
    Can (RS R S T, ALL s : (Sp R).pt T, getE s.hom ⟶ₑ
      INPUT u : Sp R ⟶ Sp S, getE (u.pt s).hom) := by
  eff_intro _ _ _ _ _ _ _ _ _ s _ u
  eff_change getE (s.hom ≫ u)
  eff

end SpecEff

/-! ## Unfolding rules -/

namespace SchEff

open AGFrame SFT

instance repSchHom' {R : Type} [CommRing R] [ERep R]
    (X Y : SchFT R) [AGFrame X] [AGFrame Y] : ERep (SFT.Hom X Y) :=
  repSchHom X Y

@[effect] lemma dsch_obj :
    Can (RS R, INPUT X : DSch R, schemeData X.obj) := by
  eff_intro _ _ _ (X, h)
  eff_apply h

@[effect] lemma dsch_mk :
    Can (RS R, ESCH R X, getE (DSch.mk X)) := by
  eff_intro _ _ _ _ _ h
  eff_apply h

@[effect] lemma arity :
    Can (RS R, ESCH R X, getE (AGFrame.arity X)) := by
  eff_intro _ _ _ _ _ h
  eff_apply h eff_fst

@[effect] lemma ker :
    Can (RS R, ESCH R X, epp (AGFrame.ker X)) := by
  eff_intro _ _ _ _ _ h
  eff_apply h eff_snd

@[effect] lemma id :
    Can (RS R, ESCH R X, getE (𝟙 X)) := by
  eff_intro _ _ _ _ _ h
  eff_apply h eff_snd

@[effect] lemma map_hom :
    Can (RS R, ALL (X Y : SchFT R) [AGFrame X] [AGFrame Y],
      INPUT f : X ⟶ Y, mapData X Y f.hom) := by
  eff_intro _ _ _ _ _ _ _ (f, h)
  eff_apply h

@[effect] lemma graph :
    Can (RS R, ALL (X Y : SchFT R) [AGFrame X] [AGFrame Y],
      INPUT f : X ⟶ Y, epp (AGFrame.graph f)) := by
  eff_intro _ _ _ _ _ _ _ (f, h)
  eff_apply h

@[effect] lemma hom_mk :
    Can (RS R, ALL (X Y : SchFT R) [AGFrame X] [AGFrame Y],
      ALL f h, mapData X Y f ⟶ₑ getE (SFT.Hom.mk f h : X ⟶ Y)) := by
  eff_intro _ _ _ _ _ _ _ _ _ h
  eff_apply h

@[effect] lemma map_cart :
    Can (RS R, ALL (S : Type) [CommRing S] (u : Sp R ⟶ Sp S)
          (X : SchFT R) (Y : SchFT S) [AGFrame X] [AGFrame Y],
      INPUT a : Cart u X Y, mapData X Y a.hom) := by
  eff_intro _ _ _ _ _ _ _ _ _ _ (a, h)
  eff_apply h

@[effect] lemma cart_mk :
    Can (RS R, ALL (S : Type) [CommRing S] (u : Sp R ⟶ Sp S)
          (X : SchFT R) (Y : SchFT S) [AGFrame X] [AGFrame Y],
      ALL f h, mapData X Y f ⟶ₑ getE (Cart.mk f h : Cart u X Y)) := by
  eff_intro _ _ _ _ _ _ _ _ _ _ _ _ h
  eff_apply h

@[effect] lemma cart_id :
    Can (RS R, ESCH R X, getE (Cart.id X)) := by
  eff_intro _ _ _ X _ _
  eff_change getE (𝟙 X)
  eff

@[effect] lemma cart_ofIso :
    Can (RS R, ALL (X Y : SchFT R) [AGFrame X] [AGFrame Y],
      INPUT e : X ≅ Y, getE (Cart.ofIso e)) := by
  eff_intro _ _ _ _ _ _ _ (e, h)
  eff_apply h

@[effect] lemma cart_cast :
    Can (RS R, ALL (S : Type) [CommRing S] (u u' : Sp R ⟶ Sp S)
          (X : SchFT R) (Y : SchFT S) [AGFrame X] [AGFrame Y],
      INPUT a : Cart u X Y, ALL e : u = u', getE (a.cast e)) := by
  eff_intro _ _ _ _ _ _ _ _ _ _ _ (a, h) _
  eff_apply h

end SchEff

/-! ## Search, products, base change -/

open SFT

class SchAPI : Prop where
  -- Basic
  schemes : Can (ERING R, enumerate (DSch R))
  homs : Can (ERING R, ESCH R X Y, enumerate (X ⟶ Y))
  comp : Can (ERING R, ESCH R X Y Z,
    INPUT (f : X ⟶ Y) (g : Y ⟶ Z), getE (f ≫ g))
  eq : Can (ERING R, ESCH R X Y, semiEqE (X ⟶ Y))
  eqHom : Can (ERING R, ESCH R X Y,
    INPUT f g : X ⟶ Y, semi (f.hom = g.hom))
  isIsoHom : Can (ERING R, ESCH R X Y,
    INPUT f : X ⟶ Y, semi (IsIso f.hom))

  -- Composition and comparison with varying bases (manual)
  -- Needn't specify the base for g.
  mapComp : Can (ERING R S T, ESCH R X, ESCH S Y, ESCH T Z,
    INPUT u : Sp R ⟶ Sp S,
      ALL (f : X.X ⟶ Y.X) (g : Y.X ⟶ Z.X) (_ : f ≫ Y.π = X.π ≫ u),
        mapData X Y f ⟶ₑ mapData Y Z g ⟶ₑ mapData X Z (f ≫ g))
  mapEq : Can (ERING R S, ESCH R X, ESCH S Y,
    ALL (f g : X.X ⟶ Y.X) (_ : f ≫ Y.π = g ≫ Y.π),
      mapData X Y f ⟶ₑ mapData X Y g ⟶ₑ semi (f = g))

  -- Terminal object, products
  base : Can (ERING R, schemeData (base (Sp R)))
  terminal : Can (ERING R, ESCH R X, getE X.toBase)
  prod : Can (ERING R, ESCH R X Y,
    schemeData (X.prod Y) ∧ₑ getE (fst X Y) ∧ₑ getE (snd X Y))
  pair : Can (ERING R, ESCH R X Y Z,
    INPUT (f : X ⟶ Y) (g : X ⟶ Z), getE (pair f g))
  prodMap : Can (ERING R, ESCH R X X' Y Y',
    INPUT (f : X ⟶ X') (g : Y ⟶ Y'), getE (prodMap f g))
  prodIso : Can (ERING R, ESCH R X X' Y Y',
    INPUT (e : X ≅ X') (d : Y ≅ Y'), getE (prodIso e d))

  -- Change of base
  bc : Can (ERING R S, ESCH R X, INPUT u : Sp S ⟶ Sp R,
    schemeData (X.baseChange u) ∧ₑ getE (X.cart u))
  bcf : Can (ERING R S, ESCH R X Y, INPUT (u : Sp S ⟶ Sp R) (f : X ⟶ Y),
    getE (f.baseChange u))
  carts : Can (ERING R S, ESCH R X, ESCH S Y, INPUT u : Sp R ⟶ Sp S,
    enumerate (Cart u X Y) ∧ₑ semiEqE (Cart u X Y))
  cartComp : Can (ERING R S T, ESCH R X, ESCH S Y, ESCH T Z,
    INPUT (u : Sp R ⟶ Sp S) (v : Sp S ⟶ Sp T) (a : Cart u X Y) (b : Cart v Y Z),
      getE (a.comp b))
  cartMaps : Can (ERING R S, ESCH R X Y, ESCH S X' Y',
    INPUT (u : Sp R ⟶ Sp S) (a : Cart u X X') (b : Cart u Y Y'),
      (INPUT (f : X ⟶ Y) (g : X' ⟶ Y'), semi (a.Comm b f g)) ∧ₑ
      (INPUT g : X' ⟶ Y', getE (a.liftMap b g)) ∧ₑ
      (INPUT e : X' ≅ Y', getE (a.liftIso b e)) ∧ₑ
      getE (a.prod b))
  cartBase : Can (ERING R S, INPUT u : Sp R ⟶ Sp S, getE (Cart.base u))
  cartIso : Can (ERING R S, ESCH R X Y, ESCH S Z,
    INPUT (u : Sp R ⟶ Sp S) (a : Cart u X Z) (b : Cart u Y Z), getE (a.iso b))

namespace SchAPI

attribute [effect] schemes homs comp eq eqHom isIsoHom
  base terminal prod pair prodMap prodIso
  bc bcf carts cartComp cartMaps cartBase cartIso

end SchAPI

namespace SchEff

variable [SchAPI]

@[effect] lemma bcBaseIso :
    Can (ERING R S, INPUT u : Sp R ⟶ Sp S, getE (baseChangeBaseIso u)) := by
  unfold baseChangeBaseIso
  eff

@[effect] lemma bcProdIso :
    Can (ERING R S, ESCH S X Y, INPUT u : Sp R ⟶ Sp S,
      getE (baseChangeProdIso X Y u)) := by
  unfold baseChangeProdIso
  eff

@[effect] lemma bcIdIso :
    Can (ERING R, ESCH R X, getE X.baseChangeIdIso) := by
  unfold baseChangeIdIso
  eff

@[effect] lemma bcCompIso :
    Can (ERING R S T, ESCH T X,
      INPUT (u : Sp R ⟶ Sp S) (v : Sp S ⟶ Sp T) (w : Sp R ⟶ Sp T),
        ALL h, getE (X.baseChangeCompIso u v w h)) := by
  unfold baseChangeCompIso
  eff

@[effect] lemma bcObj :
    Can (ERING R S, ESCH R X, INPUT u : Sp S ⟶ Sp R,
      schemeData ((baseChangeFunctor u).obj X)) := by
  eff_intro _ _ _ _ _ _ _ _ _ _ X _ _ u
  eff_change schemeData (X.baseChange u)
  eff

@[effect] lemma bcMap :
    Can (ERING R S, ESCH R X Y, INPUT (u : Sp S ⟶ Sp R) (f : X ⟶ Y),
      getE ((baseChangeFunctor u).map f)) := by
  eff_intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ u f
  eff_change getE (f.baseChange u)
  eff

-- Best when applied explicitly to a pair of schemes.
@[effect] lemma prodObj :
    Can (ERING R, ESCH R X Y, schemeData ((prodFunctor _).obj (X,Y))) := by
  eff_intro _ _ _ _ _ X _ _ Y _ _
  eff_change schemeData (X.prod Y)
  eff

end SchEff

end OAI.NumberTheory.Transcendence.Effective
