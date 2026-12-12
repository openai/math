module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.SubAPI
public import OAI.NumberTheory.Transcendence.Eff.RingEquiv

/-! # Specifications: regular functions and points

Regular functions have two interfaces:

* For sections use `getE s` (`s : Γ(X.X, U)`).
* For raw functions use `regData X U s`. Only depends on the restriction to U.

For points:

* For `x : X.pt s`, use `getE x`, with `getE s.hom` as a separate input.
  The whole type is enumerable.
* Or for `x : X.X.pt A`, use `pointData X x`, including the base point data.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective

/-! ### Typed wrappers

For instance synthesis it's necessary to specify which `SchFT` to
use; `Γ(Sp R, ⊤)` itself doesn't say this.
-/

section
variable {R : Type} [CommRing R]

@[implicit_reducible]
def globalBase (R : Type) [CommRing R] : R ≃+* Γ((base (Sp R)).X, ⊤) :=
  Sp.global

@[implicit_reducible]
def topIso [IsNoetherianRing R] (X : SchFT R) (U : X.X.Opens) :
    Γ((X.openSub U).X, ⊤) ≅ Γ(X.X, U) :=
  U.topIso

def rawAgree (X : SchFT R) (U : X.X.Opens) (f g : X.X.Raw) : Prop :=
  ∀ x ∈ U, f x = g x
end

class RegAPI : Prop where
  -- Inverting an invertible ring hom, by search (general rule)
  inv : Can (ALL (R S : CommRingCat.{0}) [ERep R] [ERep S],
    enumerate R ⟶ₑ semiEqE S ⟶ₑ INPUT f : R ⟶ S, ALL [IsIso f], getE (inv f))

  -- Section ring
  sections : Can (ERING R, ESCH R X, INPUT U : X.X.Opens, enumRing Γ(X.X, U))
  res : Can (ERING R, ESCH R X, INPUT U V : X.X.Opens,
    ALL i : Opposite.op U ⟶ Opposite.op V, getE (X.X.presheaf.map i))
  app : Can (ERING R S, ESCH R X, ESCH S Y,
    ALL f, fullMapData X Y f ⟶ₑ
      (getE f.appTop ∧ₑ
       (INPUT U : Y.X.Opens, getE (f.app U)) ∧ₑ
       (INPUT (U : Y.X.Opens) (V : X.X.Opens), ALL h, getE (f.appLE U V h))))
  appIso : Can (ERING R, ESCH R X Y, INPUT f : X ⟶ Y,
    ALL [IsOpenImmersion f.hom], INPUT U : X.X.Opens, getE (f.hom.appIso U))
  basicOpen : Can (ERING R, ESCH R X, INPUT (U : X.X.Opens) (s : Γ(X.X, U)),
    getE (X.X.basicOpen s))

  topIso : Can (ERING R, ESCH R X, INPUT U : X.X.Opens, getE (topIso X U))

  -- Ideals
  ofIdeal : Can (ERING R, ESCH R X, INPUT I : Ideal Γ(X.X, ⊤),
    getE (Scheme.IdealSheafData.ofIdealTop I))
  ideal : Can (ERING R, ESCH R X, INPUT (I : X.X.IdealSheafData) (U : X.X.affineOpens),
    getE (I.ideal U))

  -- Spectrum
  global : Can (ERING R, getE (globalBase R))
  adj : Can (ERING R S, ESCH R X,
    ALL f, fullMapData X (base (Sp S)) f ⟶ₑ getE (Sp.adj f))
  adjSymm : Can (ERING R S, ESCH R X,
    INPUT φ, fullMapData X (base (Sp S)) (Sp.adj.symm φ))
  sp : Can (ERING R S, INPUT u : Sp R ⟶ Sp S,
    fullMapData (base (Sp R)) (base (Sp S)) u)

  -- Raw functions
  rawConst : Can (ERING R, ESCH R X, INPUT U : X.X.Opens,
    regData X U 0 ∧ₑ regData X U 1)
  rawBin : Can (ERING R, ESCH R X, INPUT U : X.X.Opens, ALL f g,
    regData X U f ⟶ₑ regData X U g ⟶ₑ
      (semi (rawAgree X U f g) ∧ₑ
       regData X U (f + g) ∧ₑ regData X U (f - g) ∧ₑ regData X U (f * g)))
  rawNeg : Can (ERING R, ESCH R X, INPUT U : X.X.Opens, ALL f,
    regData X U f ⟶ₑ regData X U (-f))
  rawPow : Can (ERING R, ESCH R X, INPUT U : X.X.Opens, ALL f,
    regData X U f ⟶ₑ INPUT n : ℕ, regData X U (f ^ n))
  rawMap : Can (ERING R S, ESCH R X, ESCH S Y,
    ALL f, fullMapData X Y f ⟶ₑ INPUT V : Y.X.Opens, ALL g,
      regData Y V g ⟶ₑ regData X (f ⁻¹ᵁ V) (f.rawMap g))

  rawMapTop : Can (ERING R S, ESCH R X, ESCH S Y,
    ALL f, fullMapData X Y f ⟶ₑ ALL g,
      regData Y ⊤ g ⟶ₑ regData X ⊤ (f.rawMap g))
  rawRes : Can (ERING R, ESCH R X, INPUT U V : X.X.Opens,
    ALL (_ : U ≤ V), ALL f, regData X V f ⟶ₑ regData X U f)
  spRaw : Can (ERING R, INPUT r : R, regData (base (Sp R)) ⊤ (Sp.raw r))
  spCoord : Can (ERING R S, ESCH R X,
    ALL f, fullMapData X (base (Sp S)) f ⟶ₑ INPUT (U : X.X.Opens) (s : S),
      regData X U (f.spCoord s))

namespace RegAPI

-- adj is manual (potential loop with fullMapData).
attribute [effect] inv sections res app appIso basicOpen topIso ofIdeal ideal
  global adjSymm rawConst rawBin rawNeg rawPow rawMap rawMapTop spRaw spCoord
attribute [effect low] sp

end RegAPI

namespace RegEff

@[effect] lemma adj_pi [RegAPI] [FullMapAPI] :
    Can (ERING R, ESCH R X, getE (Sp.adj X.π)) := by
  eff [RegAPI.adj]

local macro "RAW " X:ident ppSpace U:ident ", " t:term : term =>
  `(ALL (R : Type) [CommRing R] [ERep R]
        ($X:ident : SchFT R) [AGFrame $X]
        ($U:ident : (SFT.X $X).Opens), $t)

lemma raw_congr :
    Can (RAW X U, ALL f g, ALL _ : rawAgree X U f g,
      regData X U f ⟶ₑ regData X U g) := by
  eff_intro _ _ _ X _ U f g h e
  have : AGFrame.regGraph X U f = AGFrame.regGraph X U g := PP.pred_ext fun _ _ _ _ _ =>
    exists_congr fun x => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun hx => by rw [x.eval_congr (h _ hx)]
  unfold regData
  rw [← this]
  eff_apply e

@[effect] lemma rawOf :
    Can (RAW X U, INPUT s : Γ(X.X, U), regData X U (X.X.rawOf U s)) := by
  eff_intro _ _ _ _ _ _ (s, h)
  eff_apply h

@[effect] lemma sectionOf :
    Can (RAW X U, ALL (s : X.X.Raw) (h : X.X.RegOn U s),
      regData X U s ⟶ₑ getE h.sectionOf) := by
  eff_intro R _ _ X _ U s h _
  eff_change regData X U (X.X.rawOf U h.sectionOf)
  eff_apply raw_congr R X U s
  · intro y hy
    rw [X.X.rawOf_apply _ hy, h.germOs_sectionOf]
  · eff

end RegEff

/-! ## Point rules -/

namespace PointEff

@[effect] lemma val :
    Can (ERING R A, ESCH R X, ALL s : (Sp R).pt A, getE s.hom ⟶ₑ
      INPUT x : X.pt s, pointData X x.val) := by
  eff_intro _ _ _ _ _ _ _ _ _ _ _ _ _ s _ (x, h)
  eff_split
  · eff_apply h
  · rw [x.property]
    eff

@[effect] lemma mk :
    Can (ERING R A, ESCH R X, ALL (s : (Sp R).pt A) (x : X.X.pt A),
      ptData X x ⟶ₑ ALL h, getE (⟨x, h⟩ : X.pt s)) := by
  eff_intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _
  eff_apply h

end PointEff

class PointAPI : Prop where
  -- Points in the fiber
  points : Can (ERING R A, ESCH R X, ALL s : (Sp R).pt A, getE s.hom ⟶ₑ
    (enumerate (X.pt s) ∧ₑ semiEqE (X.pt s)))

  -- pointData ↔ fullMapData
  hom : Can (ERING R A, ESCH R X, ALL x : X.X.pt A, pointData X x ⟶ₑ
    fullMapData (base (Sp A)) X x.hom)
  mkPt : Can (ERING R A, ESCH R X, ALL f : Sp A ⟶ X.X,
    fullMapData (base (Sp A)) X f ⟶ₑ pointData X ⟨f⟩)
  sp : Can (ERING R A, ALL s : (Sp R).pt A, getE s.hom ⟶ₑ
    (pointData (base (Sp R)) s ∧ₑ getE (basePt s)))

  -- Maps
  pt : Can (ERING R S A, ESCH R X, ESCH S Y,
    ALL (f : X.X ⟶ Y.X) (x : X.X.pt A),
      fullMapData X Y f ⟶ₑ pointData X x ⟶ₑ pointData Y (f.pt x))
  map : Can (ERING R A B, ESCH R X, ALL x : X.X.pt A,
    pointData X x ⟶ₑ INPUT φ : A →+* B, pointData X (x.map φ))

  -- Local rings
  mem : Can (ERING R A, ALL [IsLocalRing A], ESCH R X,
    ALL x : X.X.pt A, pointData X x ⟶ₑ
      INPUT U : X.X.Opens, semi (x.support ∈ U))
  eval : Can (ERING R A, ALL [IsLocalRing A], ESCH R X,
    ALL x : X.X.pt A, pointData X x ⟶ₑ
      INPUT U : X.X.Opens, ALL _ : x.support ∈ U,
        ALL f, regData X U f ⟶ₑ getE (x.eval f))
  names : Can (ERING R A, ALL [IsLocalRing A], ESCH R X,
    ALL x : X.X.pt A, pointData X x ⟶ₑ
      INPUT a, semi (AGFrame.names a x))
  ofName : Can (ERING R A, ALL [IsLocalRing A], ESCH R X,
    ALL s : (Sp R).pt A, getE s.hom ⟶ₑ
      ALL x : X.pt s, INPUT a, ALL _ : AGFrame.names a x.val, getE x)

  -- Fields
  decEq : Can (ERING R, EFIELD K, ESCH R X, ALL s : (Sp R).pt K,
    getE s.hom ⟶ₑ decEqE (X.pt s))
  memField : Can (ERING R, EFIELD K, ESCH R X,
    ALL x : X.X.pt K, pointData X x ⟶ₑ
      ((ALL s, setData X s ⟶ₑ getE (x.support ∈ s)) ∧ₑ
       (INPUT U : X.X.Opens, getE (x.support ∈ U))))

  -- Operations
  prod : Can (ERING R A, ESCH R X Y, ALL s : (Sp R).pt A, getE s.hom ⟶ₑ
    (getE (⇑(prodPtEquiv X Y s)) ∧ₑ getE (⇑(prodPtEquiv X Y s).symm)))
  cart : Can (ERING R S A, ESCH R X, ESCH S Y,
    INPUT (u : Sp R ⟶ Sp S) (a : Cart u X Y),
      ALL s : (Sp R).pt A, getE s.hom ⟶ₑ
        (getE (⇑(a.ptEquiv s)) ∧ₑ getE (⇑(a.ptEquiv s).symm)))

namespace PointAPI

-- eval (the open may not be apparent) and ofName are manual.
attribute [effect] points hom mkPt pt map mem names decEq memField prod cart
attribute [effect low] sp

end PointAPI

namespace PointEff

variable [PointAPI]

@[effect] lemma pt [FullMapAPI] :
    Can (ERING R A, ESCH R X Y, INPUT f : X ⟶ Y, ALL s : (Sp R).pt A,
      getE s.hom ⟶ₑ INPUT x : X.pt s, getE (f.pt x)) := by
  unfold SFT.Hom.pt
  eff

@[effect] lemma cart_pt [FullMapAPI] :
    Can (ERING R S A, ESCH R X, ESCH S Y,
      INPUT (u : Sp R ⟶ Sp S) (a : Cart u X Y), ALL s : (Sp R).pt A,
        getE s.hom ⟶ₑ INPUT x : X.pt s, getE (a.pt x)) := by
  unfold Cart.pt
  eff

@[effect] lemma map :
    Can (ERING R A B, ESCH R X, ALL s : (Sp R).pt A, getE s.hom ⟶ₑ
      INPUT (x : X.pt s) (φ : A →+* B), getE (x.map φ)) := by
  unfold SFT.pt.map
  eff

@[effect low] lemma eval_top [SubAPI] :
    Can (ERING R A, ALL [IsLocalRing A], ESCH R X,
      ALL x : X.X.pt A, pointData X x ⟶ₑ
        ALL f, regData X ⊤ f ⟶ₑ getE (x.eval f)) := by
  eff_intro R _ _ _ _ A _ _ _ _ _ X _ _ x _ _ _
  eff_apply PointAPI.eval R A X x ⊤ trivial <;> eff

@[effect] lemma eval_section :
    Can (ERING R A, ALL [IsLocalRing A], ESCH R X,
      ALL x : X.X.pt A, pointData X x ⟶ₑ
        INPUT (U : X.X.Opens) (s : Γ(X.X, U)), ALL _ : x.support ∈ U,
          getE (x.eval (X.X.rawOf U s))) := by
  eff_intro R _ _ _ _ A _ _ _ _ _ X _ _ x _ U _ hx
  eff_apply PointAPI.eval R A X x U hx <;> eff

end PointEff

end OAI.NumberTheory.Transcendence.Effective
