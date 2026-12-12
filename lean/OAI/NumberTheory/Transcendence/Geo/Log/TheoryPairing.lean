module

public import OAI.NumberTheory.Transcendence.Geo.Log.Subtheory
public import OAI.NumberTheory.Transcendence.Deep.CDGASh.DiagramPairing

/-!
# Pairings of theories

In particular cup products on forms and on de Rham cochains.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Transcendence.DiffSpace

variable {P Q R : Theory} {P' Q' R' : Theory}
variable {J I : Type*} [Category* J] [Category* I] {X Y : J ⥤ DiffSpace}
variable {K : Type} [CommRing K]

structure TheoryPairing (P Q R : Theory) where
  app (A : DiffSpace) : Cx.Pairing (P.obj A) (Q.obj A) (R.obj A)
  naturality {A B : DiffSpace} (f : A ⟶ B) :
    (app B).Maps (app A) (P.map f) (Q.map f) (R.map f)
  bilinear {A : DiffSpace} {K : Type} [CommRing K] (s : A.Scalar K) :
    letI := P.scalar s
    letI := Q.scalar s
    letI := R.scalar s
    (app A).Bilinear K

namespace TheoryPairing

-- Alias for performance
def obj (p : TheoryPairing P Q R) (A : DiffSpace) :
    Cx.Pairing (P.obj A) (Q.obj A) (R.obj A) := p.app A

def Maps (p : TheoryPairing P Q R) (q : TheoryPairing P' Q' R')
    (a : TheoryMap P P') (b : TheoryMap Q Q') (c : TheoryMap R R') : Prop :=
  ∀ A, (p.obj A).Maps (q.obj A) (a.obj A) (b.obj A) (c.obj A)

variable (p : TheoryPairing P Q R)

@[ext] lemma ext (q : TheoryPairing P Q R) (h : ∀ A, p.obj A = q.obj A) : p = q := by
  unfold obj at h
  cases p; cases q; cases funext h; rfl

def eval (X : J ⥤ DiffSpace) :
    Cx.PairingF (P.eval X) (Q.eval X) (R.eval X) where
  app i := p.obj (X.obj i.unop)
  naturality f := p.naturality (X.map f.unop)

lemma eval_app (X : J ⥤ DiffSpace) (i) :
    (p.eval X).app i = p.obj (X.obj i.unop) := rfl

lemma eval_bilinear (s : Scalars X K) :
    letI := P.scalars s
    letI := Q.scalars s
    letI := R.scalars s
    (p.eval X).Bilinear K :=
  fun i => p.bilinear (s.app i.unop)

lemma eval_nat (η : X ⟶ Y) :
    (p.eval Y).Maps (p.eval X) (P.nat η) (Q.nat η) (R.nat η) :=
  fun _ => p.naturality _

lemma eval_reindex (X : J ⥤ DiffSpace) (G : I ⥤ J) :
    p.eval (G ⋙ X) = (p.eval X).whisker G.op := rfl

variable {p} {q : TheoryPairing P' Q' R'}
  {a : TheoryMap P P'} {b : TheoryMap Q Q'} {c : TheoryMap R R'}

lemma Maps.eval (h : p.Maps q a b c) (X : J ⥤ DiffSpace) :
    (p.eval X).Maps (q.eval X) (a.eval X) (b.eval X) (c.eval X) :=
  fun _ => h _

lemma Maps.comp {P'' Q'' R'' : Theory} {r : TheoryPairing P'' Q'' R''} {a' b' c'}
    (k : q.Maps r a' b' c') (h : p.Maps q a b c) :
    p.Maps r (a'.comp a) (b'.comp b) (c'.comp c) :=
  fun A => (k A).comp (h A)

end TheoryPairing

attribute [local irreducible]
  CxSh.sectionCx CxSh.Arrow.onSection CxSh.Pairing.onSection
  CxSh.god CxSh.Arrow.rg CxSh.Hom.rg CxSh.intoRsections CxSh.Pairing.onCochains

namespace SheafTheory

structure Pairing (S T U : SheafTheory) where
  data : S.data.Pairing T.data U.data
  bilinear {A : DiffSpace} {K : Type} [CommRing K] (s : A.Scalar K) :
    letI := S.scalar s
    letI := T.scalar s
    letI := U.scalar s
    (data.app A).Bilinear K

namespace Pairing

variable {S T U S' T' U' : SheafTheory}

def Maps (p : Pairing S T U) (q : Pairing S' T' U')
    (a : Hom S S') (b : Hom T T') (c : Hom U U') : Prop :=
  p.data.Maps q.data a.hom b.hom c.hom

variable (p : Pairing S T U)

def global : TheoryPairing S.global T.global U.global where
  app A := (p.data.app A).global
  naturality f := (p.data.naturality f).global
  bilinear {A K} _ s := by
    let := S.scalar s
    let := T.scalar s
    let := U.scalar s
    have h : (p.data.app A).Bilinear K := p.bilinear s
    exact h.global

lemma global_eval (X : J ⥤ DiffSpace) :
    p.global.eval X = (p.data.whisker X).global := rfl

def hyper : TheoryPairing S.hyper T.hyper U.hyper where
  app A := (p.data.app A).rg
  naturality f := (p.data.naturality f).rg
  bilinear {A K} _ s := by
    let := S.scalar s
    let := T.scalar s
    let := U.scalar s
    have h : (p.data.app A).Bilinear K := p.bilinear s
    exact h.rg

lemma hyper_eval (X : J ⥤ DiffSpace) :
    p.hyper.eval X = (p.data.whisker X).rg := rfl

lemma into : p.global.Maps p.hyper S.into T.into U.into :=
  fun A => (p.data.app A).maps_intoRsections

variable {p} {q : Pairing S' T' U'}
variable {a : Hom S S'} {b : Hom T T'} {c : Hom U U'}

lemma Maps.global (h : p.Maps q a b c) :
    p.global.Maps q.global a.global b.global c.global :=
  fun A => (h A).arrow.global

lemma Maps.hyper (h : p.Maps q a b c) :
    p.hyper.Maps q.hyper a.hyper b.hyper c.hyper :=
  fun A => (h A).rg

end Pairing
end SheafTheory

/-! ### Cup -/

def wedge : deRham.Pairing deRham deRham where
  data := (diffs (𝟭 DiffSpace)).cdga.cup
  bilinear s := s.constMap.cup_bilinear

lemma wedge_app (A : DiffSpace) : wedge.data.app A = A.cdga.cup := rfl

/-- Wedge on global forms. -/
def sectionCup : TheoryPairing sections sections sections := wedge.global

/-- Cup product. -/
def cup : TheoryPairing derived derived derived := wedge.hyper

lemma cup_into : sectionCup.Maps cup into into into := wedge.into

lemma sectionCup_obj (A : DiffSpace) : sectionCup.obj A = A.cdga.cup.global := rfl

lemma cup_obj (A : DiffSpace) : cup.obj A = A.cdga.cup.rg := rfl

lemma sectionCup_eval (X : J ⥤ DiffSpace) :
    sectionCup.eval X = (diffs X).cdga.cup.global := rfl

lemma cup_eval (X : J ⥤ DiffSpace) :
    cup.eval X = (diffs X).cdga.cup.rg := rfl

end OAI.NumberTheory.Transcendence.DiffSpace
