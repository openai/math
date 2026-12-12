module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.ModelJLine
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion

/-! # Surface lemmas for model construction

Assembly interface for normal schemes and finite covers.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Surface

def NormalAt (X : Scheme.{0}) (x : X) : Prop :=
  IsDomain (X.Os x) ∧ IsIntegrallyClosed (X.Os x)

/-- Stalks are integrally closed domains. -/
def IsNormal (X : Scheme.{0}) : Prop := ∀ x, NormalAt X x

/-- Normal extension and finite covers. -/
class Theory : Prop where
  /-- Going down, expressed in terms of coheight. -/
  coheight {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
    (n : IsNormal Y) (hf : ∀ x, IsMax x → IsMax (f x)) (x : X) :
    Order.coheight (f x) = Order.coheight x
  /-- Extend rational maps that generically lie over a finite morphism. -/
  lift {X Y S : Scheme.{0}} [IsLocallyNoetherian X] (n : IsNormal X)
    (f : X ⟶ S) (g : Y ⟶ S) [IsFinite g]
    (F : ∀ x, IsMax x → Y.pt (X.residueField x))
    (h : ∀ x hx, g.pt (F x hx) = f.pt (X.ptRes x)) :
    ∃ a : X ⟶ Y, a ≫ g = f ∧ ∀ x hx, a.pt (X.ptRes x) = F x hx
  /-- Compactify finite covers over an open of the integral projective line. -/
  compactify {U Y : Scheme.{0}} (i : U ⟶ POne) [IsOpenImmersion i]
    (j : Y ⟶ U) [IsFinite j]
    (n : IsNormal Y) (hj : ∀ y, IsMax y → IsMax (j y)) :
    ∃ (X : Scheme.{0}) (a : Y ⟶ X) (g : X ⟶ POne),
      IsNormal X ∧ IsFinite g ∧ Flat g ∧ IsPullback a j g i
  /-- Serre criterion over the line, for the finite flat case. -/
  normal {X : Scheme.{0}} {R : Type} [CommRing R] [IsDedekindDomain R]
    (j : X ⟶ ProjectiveLine (Sp R)) [IsFinite j] [Flat j]
    (h : ∀ x, Order.coheight x ≤ 1 → NormalAt X x) :
    IsNormal X
  /-- Tangent criterion over regular base, when dimensions suffice. -/
  etaleAt {X Y : Scheme.{0}} (f : X ⟶ Y) [LocallyOfFinitePresentation f]
    {K : Type} [Field K] (x : X.pt K)
    (ht : Subsingleton (f.Tangent x))
    (hr : IsRegularLocalRing (Y.Os (f x.support)))
    (hd : Order.coheight (f x.support) ≤ Order.coheight x.support) :
    f.EtaleAt x.support

end OAI.NumberTheory.Transcendence.Modularity.LLC.Surface
