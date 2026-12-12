module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.AffineAPI
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Line
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Gm
public import OAI.NumberTheory.Transcendence.Eff.MatrixDefs

/-! # Specifications: affine line, Gm, punctured lines -/

@[expose] public section
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Polynomial

namespace OAI.NumberTheory.Transcendence.Effective

open Curves

namespace LineEff

@[effect] lemma d :
    Can (ALL (k : Type) [Field k] [ERep k], INPUT L : Line k, getE L.d) := by
  eff_intro _ _ _ (L, h)
  eff_apply h

@[effect] lemma mk :
    Can (ALL (k : Type) [Field k] [ERep k], INPUT p : k[X], ALL h, getE (Line.mk p h)) := by
  eff_intro _ _ _ (p, h) _
  eff_apply h

local macro "SOL " ι:ident ppSpace A:ident ", " t:term : term =>
  `(ALL (R $A:ident M : Type) [CommRing R] [CommRing $A] [CommRing M]
        [Algebra R $A] [ERep $A] [ERep M] ($ι:ident : R →+* M), $t)

@[effect low] lemma sol :
    Can (SOL ι A, INPUT p : Sol ι A, getE p.toRingHom ∧ₑ getE (⇑p)) := by
  eff_intro _ _ _ _ _ _ _ _ _ _ (p, h)
  eff_split <;> eff_apply h

end LineEff

@[implicit_reducible]
def globalA1 (R : Type) [CommRing R] : R[X] ≃+* Γ((A1 R).X, ⊤) :=
  Sp.global

class LineAPI : Prop where
  -- The punctured line
  lines : Can (EFIELD k, enumerate (Line k) ∧ₑ decEqE (Line k))
  punctured : Can (EFIELD k, INPUT s : Finset k, getE (Line.punctured s))
  map : Can (EFIELD k K, INPUT (L : Line k) (ι : k →+* K), getE (L.map ι))
  line : Can (EFIELD k, INPUT L : Line k,
    enumRing L.R ∧ₑ decEqE L.R ∧ₑ
    getE (algebraMap k L.R) ∧ₑ getE (algebraMap k[X] L.R) ∧ₑ getE L.t)
  eval : Can (EFIELD k, ALL (M : Type) [CommRing M] [ERep M], enumRing M ⟶ₑ
    INPUT (L : Line k) (ι : k →+* M) (z : M), ALL h, getE (L.eval ι z h))
  fraction : Can (EFIELD k, INPUT (L : Line k) (x : L.R),
    FIND p : k[X] × ℕ, x * (algebraMap _ _ L.d) ^ p.2 = algebraMap _ _ p.1)

  -- Global sections
  evalΓ : Can (ERING R A, ESCH R X, ALL x : X.X.pt A, pointData X x ⟶ₑ
    (getE x.evalΓ ∧ₑ getE (⇑x.evalUnit)))
  unitMap : Can (ERING R S, ESCH R X, ESCH S Y, ALL f, fullMapData X Y f ⟶ₑ
    getE (⇑f.unitMap))

  -- Affine line
  a1 : Can (ERING R,
    schemeData (A1 R) ∧ₑ getE (A1.coord R) ∧ₑ getE (globalA1 R) ∧ₑ
    fullMapData (base (Sp R[X])) (A1 R) (𝟙 (Sp R[X])) ∧ₑ
    fullMapData (A1 R) (base (Sp R[X])) (𝟙 (Sp R[X])))
  point : Can (ERING R A, INPUT φ : R[X] →+* A, pointData (A1 R) (Sp.pt φ))
  gm : Can (ERING R,
    schemeData (Gm R) ∧ₑ getE (Gm.coord R) ∧ₑ getE (Gm.toA1 R))

  lift : Can (ERING R S, ESCH S X, ALL f,
    fullMapData X (base (Sp R)) f ⟶ₑ
      ((INPUT a, fullMapData X (A1 R) (A1.lift f a)) ∧ₑ
       (INPUT u, fullMapData X (Gm R) (Gm.lift f u))))
  ofCoord : Can (ERING R, ESCH R X,
    getE (A1.ofCoord (X := X)) ∧ₑ getE (Gm.ofCoord (X := X)))
  cart : Can (ERING R S, INPUT u : Sp R ⟶ Sp S,
    getE (A1.cart u) ∧ₑ getE (Gm.cart u))
  sectionOf : Can (ERING R, getE (A1.sectionOf (R := R)) ∧ₑ getE (Gm.sectionOf (R := R)))

  pt : Can (ERING R A, ALL s : (Sp R).pt A, getE s.hom ⟶ₑ
    (getE (⇑(A1.ptEquiv s)) ∧ₑ getE (⇑(A1.ptEquiv s).symm) ∧ₑ
     getE (⇑(Gm.ptEquiv s)) ∧ₑ getE (⇑(Gm.ptEquiv s).symm)))

namespace LineAPI
-- fraction for eff_obtain
attribute [effect] lines punctured map line eval evalΓ unitMap a1 point gm lift ofCoord cart sectionOf pt
end LineAPI

end OAI.NumberTheory.Transcendence.Effective
