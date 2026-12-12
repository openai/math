module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.SchemeAPI
public import OAI.NumberTheory.Transcendence.Geo.Point.SubCart
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-! # Specifications: effective operations with subsets and subschemes

* Opens: enumeration, equality semidecision, constructing schemes, etc.
* Likewise for ideals (quasicoherent ideal sheaves)
* Constructible subsets: boolean operations, image, preimage
* Immersion tests etc.

Only semidecision in general. Likewise we are careful not to assert
operations like scheme-theoretic image or radical here.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective

/-! ## Constructible sets -/

namespace PP

def CodesAC {R ι : Type} [CommRing R] (e : Expr R ι) (p : Pred R ι) : Prop :=
  ∀ ⦃B : Type⦄ [Field B] [IsAlgClosed B] (ρ : R →+* B) a, holds e ρ a ↔ p ρ a

end PP

section
variable {R : Type} [CommRing R]

namespace AGFrame

/-- On field-valued names, says whether the point is supported on the given subset. -/
def onSet (X : SchFT R) [AGFrame X] (s : Set X.X) : PP.Pred R (Vars X) :=
  fun A _ _ ρ a => ∃ x : X.X.pt A, X.π.pt x = Sp.pt ρ ∧ names a x ∧ x.support ∈ s

end AGFrame

variable [ERep R]

/-- Produce a formula, correct on algebraically closed fields. -/
def eppAC {ι : Type} [ERep ι] (p : PP.Pred R ι) : ETask :=
  FIND e, PP.CodesAC e p

/-- Data for a constructible set. -/
def setData (X : SchFT R) [AGFrame X] (s : Set X.X) : ETask :=
  -- The eta expansion keeps some details hidden from automation.
  ⟨(ensureE (Topology.IsConstructible s) (eppAC (AGFrame.onSet X s))).criterion⟩

end

/-- Morphisms without specifying bases. -/
class FullMapAPI : Prop where
  -- Manual rule for morphisms lying over a known morphism of bases
  over : Can (ERING R S, ESCH R X, ESCH S Y,
    INPUT u : Sp R ⟶ Sp S, ALL (f : X.X ⟶ Y.X) (_ : f ≫ Y.π = X.π ≫ u),
      mapData X Y f ⟶ₑ fullMapData X Y f)

  hom : Can (ERING R, ESCH R X Y, INPUT f : X ⟶ Y, fullMapData X Y f.hom)
  cart : Can (ERING R S, ESCH R X, ESCH S Y,
    INPUT (u : Sp R ⟶ Sp S) (a : Cart u X Y), fullMapData X Y a.hom)
  id : Can (ERING R, ESCH R X, fullMapData X X (𝟙 _))
  comp : Can (ERING R S T, ESCH R X, ESCH S Y, ESCH T Z,
    ALL f g, fullMapData X Y f ⟶ₑ fullMapData Y Z g ⟶ₑ fullMapData X Z (f ≫ g))
  pi : Can (ERING R, ESCH R X, fullMapData X (base (Sp R)) X.π)

namespace FullMapAPI
-- Priority low so if only mapData is required the simpler rule is preferred.
attribute [effect low] hom cart id comp pi
end FullMapAPI

class SubAPI : Prop where
  -- Tests
  immersion : Can (ERING R, ESCH R X Y, INPUT f : X ⟶ Y,
    semi (IsOpenImmersion f.hom) ∧ₑ semi (IsClosedImmersion f.hom) ∧ₑ semi (IsImmersion f.hom))
  empty : Can (ERING R, ESCH R X, semi (IsEmpty X.X))
  pullback : Can (ERING R, ESCH R X Y Z W,
    INPUT (f : X ⟶ Y) (g : X ⟶ Z) (f' : Y ⟶ W) (g' : Z ⟶ W),
      semi (IsPullback f.hom g.hom f'.hom g'.hom))

  -- Opens
  opens : Can (ERING R, ESCH R X, enumerate X.X.Opens ∧ₑ semiEqE X.X.Opens)
  openLE : Can (ERING R, ESCH R X, INPUT U V : X.X.Opens, semi (U ≤ V))

  openConst : Can (ERING R, ESCH R X,
    openData X ⊤ ∧ₑ openData X ⊥)
  openBin : Can (ERING R, ESCH R X, INPUT U V : X.X.Opens,
    getE (U ⊔ V) ∧ₑ getE (U ⊓ V))
  openInf : Can (ERING R, ESCH R X, ALL (ι : Type) [ERep ι], finData ι ⟶ₑ INPUT U : ι → X.X.Opens,
    getE (⨆ i, U i) ∧ₑ getE (⨅ i, U i))

  openSub : Can (ERING R, ESCH R X, INPUT U : X.X.Opens,
    schemeData (X.openSub U) ∧ₑ getE (X.openImm U))
  openIncl : Can (ERING R, ESCH R X, INPUT U V : X.X.Opens,
    ALL h : U ≤ V, getE (X.openIncl h))
  openLift : Can (ERING R, ESCH R X Y,
    INPUT (f : X ⟶ Y) (V : Y.X.Opens), ALL h, getE (f.openLift V h))
  openMap : Can (ERING R, ESCH R X Y,
    INPUT (f : X ⟶ Y) (U : X.X.Opens) (V : Y.X.Opens), ALL h, getE (f.openSub U V h))

  openPreimage : Can (ERING R S, ESCH R X, ESCH S Y, ALL f, fullMapData X Y f ⟶ₑ
    INPUT V : Y.X.Opens, getE (f ⁻¹ᵁ V))
  openRange : Can (ERING R, ESCH R X Y, INPUT f : X ⟶ Y,
    ALL [IsOpenImmersion f.hom],
      getE f.hom.opensRange ∧ₑ
      (INPUT U : X.X.Opens, getE (f.hom ''ᵁ U)))
  cartOpen : Can (ERING R S, ESCH R X, ESCH S Y,
    INPUT (u : Sp R ⟶ Sp S) (a : Cart u X Y) (U : X.X.Opens) (V : Y.X.Opens),
      ALL h, getE (a.openSub U V h))
  bcOpen : Can (ERING R S, ESCH S Y,
    INPUT (u : Sp R ⟶ Sp S) (V : Y.X.Opens), getE (baseChangeOpenIso Y u V))

  -- Ideals
  ideals : Can (ERING R, ESCH R X, enumerate X.X.IdealSheafData ∧ₑ semiEqE X.X.IdealSheafData)
  idealLE : Can (ERING R, ESCH R X, INPUT I J : X.X.IdealSheafData, semi (I ≤ J))
  idealConst : Can (ERING R, ESCH R X, idealData X ⊤ ∧ₑ idealData X ⊥)
  idealSup : Can (ERING R, ESCH R X, INPUT I J : X.X.IdealSheafData, getE (I ⊔ J))
  idealISup : Can (ERING R, ESCH R X, ALL (ι : Type) [ERep ι], finData ι ⟶ₑ
    INPUT I : ι → X.X.IdealSheafData, getE (⨆ i, I i))
  idealPreimage : Can (ERING R S, ESCH R X, ESCH S Y, ALL f, fullMapData X Y f ⟶ₑ
    INPUT J : Y.X.IdealSheafData, getE (J.comap f))

  closedSub : Can (ERING R, ESCH R X, INPUT I : X.X.IdealSheafData,
    schemeData (X.closedSub I) ∧ₑ getE (X.closedImm I))
  closedIncl : Can (ERING R, ESCH R X, INPUT I J : X.X.IdealSheafData,
    ALL h : I ≤ J, getE (X.closedIncl h))
  closedLift : Can (ERING R, ESCH R X Y,
    INPUT (f : X ⟶ Y) (J : Y.X.IdealSheafData), ALL h, getE (f.closedLift J h))
  closedMap : Can (ERING R, ESCH R X Y,
    INPUT (f : X ⟶ Y) (I : X.X.IdealSheafData) (J : Y.X.IdealSheafData),
      ALL h, getE (f.closedSub I J h))

  leKer : Can (ERING R S, ESCH R X, ESCH S Y, ALL f, fullMapData X Y f ⟶ₑ
    INPUT J : Y.X.IdealSheafData, semi (J ≤ f.ker))
  ker : Can (ERING R, ESCH R X Y, INPUT f : X ⟶ Y,
    ALL [IsClosedImmersion f.hom], getE f.hom.ker)
  supportCompl : Can (ERING R, ESCH R X, INPUT I : X.X.IdealSheafData,
    openData X I.support.compl)

  cartClosed : Can (ERING R S, ESCH R X, ESCH S Y,
    INPUT (u : Sp R ⟶ Sp S) (a : Cart u X Y) (I : X.X.IdealSheafData) (J : Y.X.IdealSheafData),
      ALL h, getE (a.closedSub I J h))
  bcClosed : Can (ERING R S, ESCH S Y,
    INPUT (u : Sp R ⟶ Sp S) (J : Y.X.IdealSheafData), getE (baseChangeClosedIso Y u J))

  -- Sets
  setConst : Can (ERING R, ESCH R X, setData X Set.univ ∧ₑ setData X ∅)
  setOpen : Can (ERING R, ESCH R X, INPUT U : X.X.Opens, setData X U)
  setSupport : Can (ERING R, ESCH R X, INPUT I : X.X.IdealSheafData, setData X I.support)
  setBin : Can (ERING R, ESCH R X, ALL s t, setData X s ⟶ₑ setData X t ⟶ₑ
    (semi (s ⊆ t) ∧ₑ semi (s = t) ∧ₑ
     setData X (s ∪ t) ∧ₑ setData X (s ∩ t) ∧ₑ setData X (s \ t)))
  setCompl : Can (ERING R, ESCH R X, ALL s, setData X s ⟶ₑ setData X sᶜ)
  setFamily : Can (ERING R, ESCH R X, ALL (ι : Type) [ERep ι] (s : ι → Set X.X),
    finData ι ⟶ₑ (INPUT i, setData X (s i)) ⟶ₑ
      (setData X (⋃ i, s i) ∧ₑ setData X (⋂ i, s i)))
  preimage : Can (ERING R S, ESCH R X, ESCH S Y, ALL f t,
    fullMapData X Y f ⟶ₑ setData Y t ⟶ₑ setData X (f ⁻¹' t))
  mapsTo : Can (ERING R S, ESCH R X, ESCH S Y, ALL f s t,
    fullMapData X Y f ⟶ₑ setData X s ⟶ₑ setData Y t ⟶ₑ semi (Set.MapsTo f s t))
  image : Can (ERING R, ESCH R X Y, INPUT f : X ⟶ Y,
    ALL s, setData X s ⟶ₑ setData Y (f.hom '' s))
  range : Can (ERING R, ESCH R X Y, INPUT f : X ⟶ Y,
    setData Y (Set.range f.hom) ∧ₑ semi (Surjective f.hom))

  -- Recover open data when set already known
  ofSet : Can (ERING R, ESCH R X, ALL s h, setData X s ⟶ₑ openData X ⟨s, h⟩)

namespace SubAPI

attribute [effect] immersion empty pullback
  opens openLE openConst openBin openInf openSub openIncl openLift openMap
  openPreimage openRange cartOpen bcOpen
  ideals idealLE idealConst idealSup idealISup idealPreimage closedSub
  closedIncl closedLift closedMap leKer ker supportCompl cartClosed bcClosed
  setConst setOpen setSupport setBin setCompl setFamily preimage mapsTo image range ofSet

end SubAPI

/-! ## The underlying inclusions

Use e.g. `openData (X.openSub U) (U.ι ⁻¹ᵁ V)` to disambiguate
the ambient scheme. Or `getE ((X.openImm U).hom ⁻¹ᵁ V)`.
-/

namespace SubEff

variable [SubAPI] [FullMapAPI]

@[effect] lemma opens_ι :
    Can (ERING R, ESCH R X, INPUT U : X.X.Opens,
      fullMapData (X.openSub U) X U.ι) := by
  eff_intro _ _ _ _ _ X _ _ U
  eff_change fullMapData (X.openSub U) X (X.openImm U).hom
  eff

@[effect] lemma subschemeι :
    Can (ERING R, ESCH R X, INPUT I : X.X.IdealSheafData,
      fullMapData (X.closedSub I) X I.subschemeι) := by
  eff_intro _ _ _ _ _ X _ _ I
  eff_change fullMapData (X.closedSub I) X (X.closedImm I).hom
  eff

@[effect] lemma homOfLE :
    Can (ERING R, ESCH R X, INPUT U V : X.X.Opens, ALL h : U ≤ V,
      fullMapData (X.openSub U) (X.openSub V) (X.X.homOfLE h)) := by
  eff_intro _ _ _ _ _ X _ _ U V h
  eff_change fullMapData (X.openSub U) (X.openSub V) (X.openIncl h).hom
  eff

end SubEff

end OAI.NumberTheory.Transcendence.Effective
