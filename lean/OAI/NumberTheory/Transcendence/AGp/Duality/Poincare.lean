module

public import OAI.NumberTheory.Transcendence.AGp.Duality.Existence
public import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange
public import Mathlib.Basic.Complex.Basic

/-!
# The dual abelian variety and Poincaré bundle

We use the definition via representing families of algebraically
trivial bundles. The field is algebraically closed; Y ranges over
separated finite type schemes (not necessarily reduced). We could
equivalently use families modulo twists from the base; in the
normalized version we compare bundles just up to isomorphism. The
universal family P characterizes D uniquely up to unique compatible
isomorphism.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp.Duality

variable {k : Type} [Field k] {A D : AGp (Sp k)} {X Y Z : SFT (Sp k)}

/-- Raw line bundles in families over Y. Use up to Isomorphic. -/
abbrev Fam (A : AGp (Sp k)) (Y : SFT (Sp k)) :=
  (A.alg.prod Y).X.Line

/-- Pull back the family. -/
def atMap (L : Fam A Y) (f : X ⟶ Y) : Fam A X :=
  (SFT.prodMap (𝟙 _) f).hom.lineMap L

/-- Fiber at a point. -/
def fiber (L : Fam A Y) (y : SFT.base (Sp k) ⟶ Y) : A.alg.X.Line :=
  (SFT.pair (𝟙 _) (A.alg.toBase ≫ y)).hom.lineMap L

/-- The family restricts to a trivial bundle along the origin. -/
def Normalized (L : Fam A Y) : Prop :=
  ((axis A Y).hom.lineMap L).Isomorphic 1

/-- In a connected family with the trivial bundle. -/
def AlgTrivial (A : AGp (Sp k)) (L : A.alg.X.Line) : Prop :=
  ∃ (T : SFT (Sp k)) (_ : ConnectedSpace T.X) (M : Fam A T)
    (t u : SFT.base (Sp k) ⟶ T), (fiber M t).Isomorphic L ∧ (fiber M u).Isomorphic 1

/-- Membership in the Pic⁰ functor on SFT. -/
def Family₀ (L : Fam A Y) : Prop :=
  Normalized L ∧ ∀ y, AlgTrivial A (fiber L y)

/-- D is dual to A, with universal family P. -/
structure IsPoincare (A D : AGp (Sp k)) (P : Fam A D.alg) : Prop where
  av : A.AbVar
  dualAv : D.AbVar
  family₀ : Family₀ P
  adds : (atMap P D.addHom).Isomorphic
    (atMap P (SFT.fst _ _) * atMap P (SFT.snd _ _))
  universal (Y : SFT (Sp k)) (L : Fam A Y) :
    Family₀ L → ∃! y : Y ⟶ D.alg, (atMap P y).Isomorphic L

class PoincareTheory : Prop where
  /-- Duality over an algebraically closed subfield of ℂ. -/
  existence {k : Type} [Field k] [IsAlgClosed k] (σ : k →+* ℂ)
    {A : AGp (Sp k)} (h : A.AbVar) :
    ∃ (D : AGp (Sp k)) (P : Fam A D.alg), IsPoincare A D P
  unique {k : Type} [Field k] [IsAlgClosed k]
    {A D D' : AGp (Sp k)} {P : Fam A D.alg} {Q : Fam A D'.alg} :
    IsPoincare A D P → IsPoincare A D' Q →
      ∃! e : D ≅ D', (atMap Q e.hom.alg).Isomorphic P
  /-- Symmetry for simultaneous negation. -/
  even {k : Type} [Field k] [IsAlgClosed k] (σ : k →+* ℂ)
    {A D : AGp (Sp k)} {P : Fam A D.alg} :
    IsPoincare A D P →
      ((A.prod D).negHom.hom.lineMap P).Isomorphic P

end OAI.NumberTheory.Transcendence.AGp.Duality
