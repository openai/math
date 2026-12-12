module

public import OAI.NumberTheory.Transcendence.Geo.Log.Diagram
public import OAI.NumberTheory.Transcendence.Geo.Topos.DiagramRG

/-!
# A total category for spaces with differential forms

`DiffSpace`: small stalks. Packing and unpacking diagrams.
`Theory`: a presheaf of complexes, with scalar actions for scalar
constants. `derived` for de Rham hypercohomology, `sections` for global
forms.

Also a performance device: high-level users can stay at this level of
abstraction rather than reducing to diagram operations. In particular
consider setting

    attribute [local irreducible] DiffSpace.derived DiffSpace.sections DiffSpace.into

where unfolding the internals isn't needed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

variable {J I : Type*} [Category* J] [Category* I]

/-- A site with a sheaf of prelog rings and a theory of differential forms. -/
structure DiffSpace where
  site : Site
  pl : PLRingSh site
  diff : DiffSh pl.log

namespace DiffSpace

variable {A B C : DiffSpace}

structure Hom (A B : DiffSpace) where
  arrow : B.pl.Arrow A.pl
  allows : B.diff.Allows A.diff arrow.toMap.log

instance : Quiver DiffSpace := ⟨Hom⟩

@[ext] lemma hom_ext {f g : A ⟶ B} (h : f.arrow = g.arrow) : f = g := by
  cases f; cases g; cases h; rfl

instance : LargeCategory DiffSpace where
  id _ := ⟨.id _, .plId _⟩
  comp f g := ⟨f.arrow.comp g.arrow, f.allows.plComp g.allows⟩
  id_comp _ := hom_ext (PLRingSh.Arrow.id_comp _)
  comp_id _ := hom_ext (PLRingSh.Arrow.comp_id _)
  assoc _ _ _ := hom_ext (PLRingSh.Arrow.comp_assoc ..)

lemma id_arrow : (𝟙 A : A ⟶ A).arrow = .id _ := rfl

lemma comp_arrow (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).arrow = f.arrow.comp g.arrow := rfl

/-! ### Diagrams -/

variable {X Y : J ⥤ DiffSpace}

abbrev sites (X : J ⥤ DiffSpace) : Sites J where
  obj i := (X.obj i).site
  map f := (X.map f).arrow.base
  map_id i := congrArg (fun a => a.arrow.base) (X.map_id i)
  map_comp f g := congrArg (fun a => a.arrow.base) (X.map_comp f g)

abbrev pls (X : J ⥤ DiffSpace) : PLRingCoeffs (sites X) where
  obj i := (X.obj i).pl
  move f := (X.map f).arrow.toMap
  move_id i := congrArg Hom.arrow (X.map_id i)
  move_comp f g := congrArg Hom.arrow (X.map_comp f g)

abbrev diffs (X : J ⥤ DiffSpace) : DiffCoeffs (pls X) where
  obj i := (X.obj i).diff
  move f := (X.map f).allows

def plsArrow (η : X ⟶ Y) : (pls Y).Arrow (pls X) where
  app i := (η.app i).arrow
  naturality f := congrArg Hom.arrow (η.naturality f)

lemma allows (η : X ⟶ Y) : (diffs Y).Allows (diffs X) (plsArrow η).toMap :=
  fun i => (η.app i).allows

end DiffSpace

namespace DiffCoeffs

variable {S T : Sites J} {P : PLRingCoeffs S} {Q : PLRingCoeffs T}
  {D : DiffCoeffs P} {E : DiffCoeffs Q}

@[implicit_reducible]
def spaces (D : DiffCoeffs P) : J ⥤ DiffSpace where
  obj i := ⟨_, P.obj i, D.obj i⟩
  map f := ⟨(P.move f).arrow, D.move f⟩
  map_id i := DiffSpace.hom_ext (P.move_id i)
  map_comp f g := DiffSpace.hom_ext (P.move_comp f g)

def Allows.transformation {f : T.Map S} {φ : PLRingCoeffs.Map f P Q} (h : D.Allows E φ) :
    E.spaces ⟶ D.spaces where
  app i := ⟨(φ.app i).arrow, h i⟩
  naturality _ _ g := DiffSpace.hom_ext (φ.naturality g)

lemma diffs_spaces (D : DiffCoeffs P) : DiffSpace.diffs D.spaces = D := rfl

lemma spaces_diffs (X : J ⥤ DiffSpace) : (DiffSpace.diffs X).spaces = X := rfl

end DiffCoeffs

namespace DiffSpace

variable {A B C : DiffSpace} {X Y : J ⥤ DiffSpace}
variable {R L : Type} [CommRing R] [CommRing L]

/-! ### Scalars -/

structure Scalar (A : DiffSpace) (R : Type) [CommRing R] where
  val : R →+* A.pl.A.Sections
  over : A.diff.Over val

namespace Scalar

/-- Scalars on spaces compatible with pullback. -/
def Maps (s : B.Scalar R) (t : A.Scalar L) (σ : R →+* L) (f : A ⟶ B) : Prop :=
  ∀ r, f.arrow.toMap.ring.sections (s.val r) = t.val (σ r)

def pre (s : A.Scalar L) (σ : R →+* L) : A.Scalar R :=
  ⟨_, s.over.pre σ⟩

lemma maps_pre (s : A.Scalar L) (σ : R →+* L) :
    (s.pre σ).Maps s σ (𝟙 A) := fun _ => rfl

def pull (s : B.Scalar R) (f : A ⟶ B) : A.Scalar R :=
  ⟨_, f.allows.over s.over⟩

lemma maps_pull (s : B.Scalar R) (f : A ⟶ B) :
    s.Maps (s.pull f) (RingHom.id _) f := fun _ => rfl

end Scalar

structure Scalars (X : J ⥤ DiffSpace) (R : Type) [CommRing R] where
  app (i : J) : (X.obj i).Scalar R
  natural {i j : J} (f : i ⟶ j) : (app j).Maps (app i) (RingHom.id _) (X.map f)

lemma Scalars.over (s : Scalars X R) : (diffs X).Over (fun i => (s.app i).val) where
  obj i := (s.app i).over
  move f := s.natural f

def Scalars.ofOver {r : ∀ i, R →+* (X.obj i).pl.A.Sections} (h : (diffs X).Over r) :
    Scalars X R where
  app i := ⟨_, h.obj i⟩
  natural f := h.move f

def Scalars.Maps (s : Scalars Y R) (t : Scalars X L) (σ : R →+* L) (η : X ⟶ Y) : Prop :=
  ∀ i, (s.app i).Maps (t.app i) σ (η.app i)

def Scalars.reindex (s : Scalars X R) (G : I ⥤ J) : Scalars (G ⋙ X) R where
  app i := s.app (G.obj i)
  natural f := s.natural (G.map f)

/-! ### Forms -/

abbrev cdga (A : DiffSpace) : CDGASh A.site := A.diff.cdga

def Hom.forms (f : A ⟶ B) : B.cdga.Arrow A.cdga := f.allows.map.arrow

lemma forms_comp (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).forms = f.forms.comp g.forms :=
  DiffSh.Allows.map_plComp (φ := g.arrow.toMap) (ψ := f.arrow.toMap) f.allows g.allows

lemma forms_id : (𝟙 A : A ⟶ A).forms = .id _ :=
  DiffSh.Allows.map_plId (P := A.pl) (D := A.diff)

@[implicit_reducible]
def Scalar.constMap (s : A.Scalar R) : A.cdga.ConstMap R := s.over.constMap

lemma Scalar.Maps.constMap {s : B.Scalar R} {t : A.Scalar L} {σ : R →+* L} {f : A ⟶ B}
    (h : s.Maps t σ f) :
    s.constMap.Maps t.constMap σ f.forms :=
  f.allows.maps s.over t.over _ h

/-! ### Sheaf theories -/

/-- Functorial complexes of sheaves, with scalar action.
-/
structure SheafTheory where
  data : Coeffs.{0, 0} (sites (𝟭 DiffSpace))
  scalar {A : DiffSpace} {R : Type} [CommRing R] (s : A.Scalar R) : (data.obj A).Scalar R
  semi {A B : DiffSpace} {R L : Type} [CommRing R] [CommRing L] {σ : R →+* L}
    {s : B.Scalar R} {t : A.Scalar L} {f : A ⟶ B} (h : s.Maps t σ f) :
    letI := scalar s
    letI := scalar t
    (data.map f).Semilinear σ

@[implicit_reducible]
def deRham : SheafTheory where
  data := (diffs (𝟭 DiffSpace)).cdga.cx
  scalar s := s.constMap.scalar
  semi h := h.constMap.semilinear

namespace SheafTheory

variable (S : SheafTheory)

abbrev coeffs (X : J ⥤ DiffSpace) : Coeffs (sites X) := S.data.pre X

def nat (η : X ⟶ Y) : (S.coeffs Y).Arrow (S.coeffs X) := S.data.preMap η

@[implicit_reducible]
def scalars (s : Scalars X R) : (S.coeffs X).Scalar R where
  scalar i := S.scalar (s.app i)
  linear f := S.semi (s.natural f)

lemma semi_nat {s : Scalars Y R} {t : Scalars X L} {σ : R →+* L} {η : X ⟶ Y}
    (h : s.Maps t σ η) :
    letI := S.scalars s
    letI := S.scalars t
    (S.nat η).Semilinear σ :=
  fun i => S.semi (h i)

end SheafTheory

/-! ### Theory: presheaf of complexes with scalars -/

structure Theory where
  obj' (A : DiffSpace) : Cx.{0}
  map' {A B : DiffSpace} (f : A ⟶ B) : obj' B ⟶ₖ obj' A
  id' (A : DiffSpace) : map' (𝟙 A) = .id _
  comp' {A B C : DiffSpace} (f : A ⟶ B) (g : B ⟶ C) : map' (f ≫ g) = (map' f).comp (map' g)
  scalar' {A : DiffSpace} {R : Type} [CommRing R] (s : A.Scalar R) : (obj' A).Scalar R
  semi' {A B : DiffSpace} {R L : Type} [CommRing R] [CommRing L] {σ : R →+* L}
    {s : B.Scalar R} {t : A.Scalar L} {f : A ⟶ B} (h : s.Maps t σ f) :
    letI := scalar' s
    letI := scalar' t
    (map' f).Semilinear σ

namespace Theory

variable (P : Theory)

-- Non-projection aliases.
@[implicit_reducible]
def obj (A : DiffSpace) : Cx := P.obj' A

def map (f : A ⟶ B) : P.obj B ⟶ₖ P.obj A := P.map' f

@[simp] lemma map_id : P.map (𝟙 A) = .id _ := P.id' _

lemma map_comp (f : A ⟶ B) (g : B ⟶ C) :
    P.map (f ≫ g) = (P.map f).comp (P.map g) := P.comp' f g

@[implicit_reducible]
def scalar (s : A.Scalar R) : (P.obj A).Scalar R := P.scalar' s

lemma semi {s : B.Scalar R} {t : A.Scalar L} {σ : R →+* L} {f : A ⟶ B}
    (h : s.Maps t σ f) :
    letI := P.scalar s
    letI := P.scalar t
    (P.map f).Semilinear σ := P.semi' h

@[implicit_reducible]
def eval (X : J ⥤ DiffSpace) : Jᵒᵖ ⥤ Cx where
  obj i := P.obj (X.obj i.unop)
  map f := P.map (X.map f.unop)
  map_id i := by rw [unop_id, X.map_id, map_id]; rfl
  map_comp f g := by rw [unop_comp, X.map_comp, map_comp]; rfl

lemma eval_obj (X : J ⥤ DiffSpace) (i) : (P.eval X).obj i = P.obj (X.obj i.unop) := rfl

lemma eval_map (X : J ⥤ DiffSpace) {i j} (f : i ⟶ j) :
    (P.eval X).map f = P.map (X.map f.unop) := rfl

lemma eval_reindex (X : J ⥤ DiffSpace) (G : I ⥤ J) :
    P.eval (G ⋙ X) = G.op ⋙ P.eval X := rfl

def nat (η : X ⟶ Y) : Cx.NatX (P.eval Y) (P.eval X) where
  app i := P.map (η.app i.unop)
  naturality f := by rw [eval_map, eval_map, ← map_comp, ← map_comp, η.naturality]

lemma nat_app (η : X ⟶ Y) (i) : (P.nat η).app i = P.map (η.app i.unop) := rfl

@[simp] lemma nat_id : P.nat (𝟙 X) = .id _ := Cx.NatX.ext fun _ => P.map_id

lemma nat_comp {Z : J ⥤ DiffSpace} (η : X ⟶ Y) (θ : Y ⟶ Z) :
    P.nat (η ≫ θ) = (P.nat η).comp (P.nat θ) :=
  Cx.NatX.ext fun i => P.map_comp (η.app i.unop) (θ.app i.unop)

lemma nat_reindex (η : X ⟶ Y) (G : I ⥤ J) :
    P.nat (Functor.whiskerLeft G η) = (P.nat η).whisker G.op := rfl

lemma nat_whiskerRight (X : J ⥤ DiffSpace) {G H : I ⥤ J} (θ : G ⟶ H) :
    P.nat (Functor.whiskerRight θ X) =
      .ofNatTrans (Functor.whiskerRight (NatTrans.op θ) (P.eval X)) := rfl

@[implicit_reducible]
def scalars (s : Scalars X R) : Cx.ScalarF R (P.eval X) where
  scalar i := P.scalar (s.app i.unop)
  linear f := P.semi (s.natural f.unop)

lemma semi_nat {s : Scalars Y R} {t : Scalars X L} {σ : R →+* L} {η : X ⟶ Y}
    (h : s.Maps t σ η) :
    letI := P.scalars s
    letI := P.scalars t
    (P.nat η).Semilinear σ :=
  fun i => P.semi (h i.unop)

end Theory

/-- Morphism between theories. -/
structure TheoryMap (P Q : Theory) where
  app (A : DiffSpace) : P.obj A ⟶ₖ Q.obj A
  naturality {A B : DiffSpace} (f : A ⟶ B) :
    (Q.map f).comp (app B) = (app A).comp (P.map f)
  linear {A : DiffSpace} {R : Type} [CommRing R] (s : A.Scalar R) :
    letI := P.scalar s
    letI := Q.scalar s
    (app A).Linear R

namespace TheoryMap

variable {P Q : Theory}

-- Alias for performance
def obj (u : TheoryMap P Q) (A : DiffSpace) : P.obj A ⟶ₖ Q.obj A := u.app A

def eval (u : TheoryMap P Q) (X : J ⥤ DiffSpace) :
    Cx.NatX (P.eval X) (Q.eval X) where
  app i := u.obj (X.obj i.unop)
  naturality _ := u.naturality _

lemma eval_app (u : TheoryMap P Q) (X : J ⥤ DiffSpace) (i) :
    (u.eval X).app i = u.obj (X.obj i.unop) := rfl

lemma eval_linear (u : TheoryMap P Q) (s : Scalars X R) :
    letI := P.scalars s
    letI := Q.scalars s
    (u.eval X).Linear R :=
  fun _ => u.linear (s.app _)

lemma eval_nat (u : TheoryMap P Q) (η : X ⟶ Y) :
    (Q.nat η).comp (u.eval Y) = (u.eval X).comp (P.nat η) :=
  Cx.NatX.ext fun _ => u.naturality _

lemma eval_reindex (u : TheoryMap P Q) (X : J ⥤ DiffSpace) (G : I ⥤ J) :
    u.eval (G ⋙ X) = (u.eval X).whisker G.op := rfl

end TheoryMap

/-! ### Sections and derived sections -/

namespace SheafTheory

variable (S : SheafTheory)

@[implicit_reducible]
def global : Theory where
  obj' A := (S.data.obj A).globalCx
  map' f := (S.data.map f).global
  id' A := by rw [S.data.map_id]; rfl
  comp' f g := by rw [S.data.map_comp]; rfl
  scalar' {A} {R} _ s := letI := S.scalar s; inferInstance
  semi' {A B R L} _ _ {σ s t f} h := by
    let := S.scalar s
    let := S.scalar t
    have hf : (S.data.map f).Semilinear σ := S.semi h
    exact hf.onSection _

@[implicit_reducible]
def hyper : Theory where
  obj' A := (S.data.obj A).Rsections
  map' f := (S.data.map f).rg
  id' A := by rw [S.data.map_id, CxSh.Arrow.rg_id]
  comp' f g := by rw [S.data.map_comp, CxSh.Arrow.rg_comp]
  scalar' {A} {R} _ s := letI := S.scalar s; inferInstance
  semi' {A B R L} _ _ {σ s t f} h := by
    let := S.scalar s
    let := S.scalar t
    have hf : (S.data.map f).Semilinear σ := S.semi h
    exact hf.rg

attribute [local irreducible] CxSh.sectionCx CxSh.god CxSh.Arrow.rg
  CxSh.Arrow.onSection CxSh.intoRsections

lemma global_eval (X : J ⥤ DiffSpace) :
    S.global.eval X = (S.coeffs X).globalCx := rfl

lemma global_nat (η : X ⟶ Y) :
    S.global.nat η = (S.nat η).global := rfl

lemma hyper_eval (X : J ⥤ DiffSpace) :
    S.hyper.eval X = (S.coeffs X).Rsections := rfl

lemma hyper_nat (η : X ⟶ Y) :
    S.hyper.nat η = (S.nat η).rg := rfl

def into : TheoryMap S.global S.hyper where
  app A := (S.data.obj A).intoRsections
  naturality f := (S.data.map f).intoRsections.symm
  linear {A} {_} _ s := letI := S.scalar s; CxSh.intoRsections_linear (S.data.obj A)

lemma into_eval (X : J ⥤ DiffSpace) :
    S.into.eval X = (S.coeffs X).intoRsections := rfl

end SheafTheory

/-- Derived global sections of differential forms. -/
@[implicit_reducible]
def derived : Theory := deRham.hyper

/-- Global sections of differential forms. -/
@[implicit_reducible]
def sections : Theory := deRham.global

/-- Map from sections to derived sections. -/
def into : TheoryMap sections derived := deRham.into

end DiffSpace
end OAI.NumberTheory.Transcendence
