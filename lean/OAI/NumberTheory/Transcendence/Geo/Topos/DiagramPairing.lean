module

public import OAI.NumberTheory.Transcendence.Geo.Topos.DiagramRG
public import OAI.NumberTheory.Transcendence.Geo.Topos.GodPairing

/-!
# Pairings on diagrams of complexes of sheaves

Applying the objectwise constructions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Coeffs

open CategoryTheory

variable {J I : Type*} [Category* J] [Category* I]
variable {S : Sites J} {T : Sites J} {R : Sites J}

@[ext]
structure Pairing (A : Coeffs S) (B : Coeffs S) (C : Coeffs S) where
  app (i : J) : CxSh.Pairing (A.obj i) (B.obj i) (C.obj i)
  naturality {i j : J} (f : i ⟶ j) :
    (app j).MapsArrow (app i) (A.map f) (B.map f) (C.map f)

namespace Pairing

variable {A : Coeffs S} {B : Coeffs S} {C : Coeffs S}
variable {A' : Coeffs S} {B' : Coeffs S} {C' : Coeffs S}
variable {D : Coeffs T} {E : Coeffs T} {F : Coeffs T}
variable (P : Pairing A B C)

def flip : Pairing B A C where
  app i := (P.app i).flip
  naturality f := (P.naturality f).flip

def global : Cx.PairingF A.globalCx B.globalCx C.globalCx where
  app i := (P.app i.unop).global
  naturality f := (P.naturality f.unop).global

def god : Pairing A.god B.god C.god where
  app i := (P.app i).god
  naturality f := (P.naturality f).god

def rg : Cx.PairingF A.Rsections B.Rsections C.Rsections where
  app i := (P.app i.unop).rg
  naturality f := (P.naturality f.unop).rg

def whisker (G : I ⥤ J) : Pairing (A.pre G) (B.pre G) (C.pre G) where
  app i := P.app (G.obj i)
  naturality f := P.naturality (G.map f)

lemma flip_app (i) : P.flip.app i = (P.app i).flip := rfl
lemma global_app (i) : P.global.app i = (P.app i.unop).global := rfl
lemma god_app (i) : P.god.app i = (P.app i).god := rfl
lemma rg_app (i) : P.rg.app i = (P.app i.unop).rg := rfl
lemma whisker_app (G : I ⥤ J) (i) : (P.whisker G).app i = P.app (G.obj i) := rfl

lemma flip_flip : P.flip.flip = P := by ext; simp [flip_app]

lemma rg_whisker (G : I ⥤ J) : (P.whisker G).rg = P.rg.whisker G.op := rfl

def MapsArrow (Q : Pairing D E F) (a : A.Arrow D) (b : B.Arrow E) (c : C.Arrow F) : Prop :=
  ∀ i, (P.app i).MapsArrow (Q.app i) (a.app i) (b.app i) (c.app i)

def Maps (Q : Pairing A' B' C') (a : A.Hom A') (b : B.Hom B') (c : C.Hom C') : Prop :=
  ∀ i, (P.app i).Maps (Q.app i) (a.app i) (b.app i) (c.app i)

lemma mapsArrow_arrow (Q : Pairing A' B' C') (a : A.Hom A') (b : B.Hom B') (c : C.Hom C') :
    P.MapsArrow Q a.arrow b.arrow c.arrow ↔ P.Maps Q a b c :=
  forall_congr' fun i => (P.app i).mapsArrow_arrow ..

lemma maps_id : P.Maps P (.id _) (.id _) (.id _) := fun i => (P.app i).maps_id

lemma mapsArrow_id : P.MapsArrow P (.id _) (.id _) (.id _) :=
  fun i => (P.app i).mapsArrow_id

lemma mapsArrow_preMap {G H : I ⥤ J} (η : G ⟶ H) :
    (P.whisker H).MapsArrow (P.whisker G) (A.preMap η) (B.preMap η) (C.preMap η) :=
  fun i => P.naturality (η.app i)

lemma maps_augment : P.Maps P.god A.augment B.augment C.augment :=
  fun i => (P.app i).maps_augment

lemma maps_intoRsections : P.global.Maps P.rg A.intoRsections B.intoRsections C.intoRsections :=
  fun i => (P.app i.unop).maps_intoRsections

namespace MapsArrow

variable {P} {Q : Pairing D E F} {a : A.Arrow D} {b : B.Arrow E} {c : C.Arrow F}

lemma left (h : P.MapsArrow Q a b c) : a.base = c.base :=
  Sites.Map.ext (funext fun i => (h i).left)

lemma right (h : P.MapsArrow Q a b c) : b.base = c.base :=
  Sites.Map.ext (funext fun i => (h i).right)

lemma flip (h : P.MapsArrow Q a b c) : P.flip.MapsArrow Q.flip b a c := fun i => (h i).flip

lemma god (h : P.MapsArrow Q a b c) :
    P.god.MapsArrow Q.god a.god b.god c.god :=
  fun i => (h i).god

lemma global (h : P.MapsArrow Q a b c) :
    P.global.Maps Q.global a.global b.global c.global :=
  fun i => (h i.unop).global

lemma rg (h : P.MapsArrow Q a b c) :
    P.rg.Maps Q.rg a.rg b.rg c.rg :=
  fun i => (h i.unop).rg

lemma whisker (h : P.MapsArrow Q a b c) (G : I ⥤ J) :
    (P.whisker G).MapsArrow (Q.whisker G) (a.pre G) (b.pre G) (c.pre G) :=
  fun i => h (G.obj i)

lemma comp {D' : Coeffs R} {E' : Coeffs R} {F' : Coeffs R} {Q' : Pairing D' E' F'}
    {a' b' c'} (k : Q.MapsArrow Q' a' b' c') (h : P.MapsArrow Q a b c) :
    P.MapsArrow Q' (a'.comp a) (b'.comp b) (c'.comp c) :=
  fun i => (k i).comp (h i)

end MapsArrow

namespace Maps

variable {P} {Q : Pairing A' B' C'} {a : A.Hom A'} {b : B.Hom B'} {c : C.Hom C'}

lemma arrow (h : P.Maps Q a b c) : P.MapsArrow Q a.arrow b.arrow c.arrow :=
  fun i => (h i).arrow

lemma flip (h : P.Maps Q a b c) : P.flip.Maps Q.flip b a c := fun i => (h i).flip

lemma god (h : P.Maps Q a b c) :
    P.god.Maps Q.god a.god b.god c.god :=
  fun i => (h i).god

lemma global (h : P.Maps Q a b c) :
    P.global.Maps Q.global a.global b.global c.global :=
  fun i => (h i.unop).arrow.global

lemma rg (h : P.Maps Q a b c) :
    P.rg.Maps Q.rg a.rg b.rg c.rg :=
  fun i => (h i.unop).rg

lemma whisker (h : P.Maps Q a b c) (G : I ⥤ J) :
    (P.whisker G).Maps (Q.whisker G) (a.pre G) (b.pre G) (c.pre G) :=
  fun i => h (G.obj i)

lemma comp {D' : Coeffs S} {E' : Coeffs S} {F' : Coeffs S} {Q' : Pairing D' E' F'}
    {a' b' c'} (k : Q.Maps Q' a' b' c') (h : P.Maps Q a b c) :
    P.Maps Q' (a'.comp a) (b'.comp b) (c'.comp c) :=
  fun i => (k i).comp (h i)

end Maps

variable {K : Type*} [Ring K]

def Assoc (Q : Pairing C A' C') (P' : Pairing B A' B') (Q' : Pairing A B' C') : Prop :=
  ∀ i, (P.app i).Assoc (Q.app i) (P'.app i) (Q'.app i)

lemma Assoc.god {P : Pairing A B C} {Q : Pairing C A' C'} {P' : Pairing B A' B'} {Q' : Pairing A B' C'}
    (h : P.Assoc Q P' Q') : P.god.Assoc Q.god P'.god Q'.god := fun i => (h i).god

def DGA (p : Pairing A A A) (e : ∀ i, (A.obj i).globalCx.E 0) : Prop :=
  ∀ i, (p.app i).DGA (e i)

lemma DGA.assoc {p : Pairing A A A} {e} (h : p.DGA e) :
    p.Assoc p p p := fun i => (h i).assoc

def Bilinear (K : Type*) [Ring K] [A.Scalar K] [B.Scalar K] [C.Scalar K] : Prop :=
  ∀ i, (P.app i).Bilinear K

attribute [local instance] scalarInt in
lemma bilinear_int : P.Bilinear ℤ := fun i => (P.app i).bilinear_int

namespace Bilinear

variable {P} [A.Scalar K] [B.Scalar K] [C.Scalar K]

lemma flip (h : P.Bilinear K) : P.flip.Bilinear K := fun i => (h i).flip

lemma global (h : P.Bilinear K) : P.global.Bilinear K := fun i => (h i.unop).global

lemma god (h : P.Bilinear K) : P.god.Bilinear K := fun i => (h i).god

lemma rg (h : P.Bilinear K) : P.rg.Bilinear K := fun i => (h i.unop).rg

lemma whisker (h : P.Bilinear K) (G : I ⥤ J) :
    (P.whisker G).Bilinear K := fun i => h (G.obj i)

end Bilinear

variable {X : Cx} {Y : Cx} {Z : Cx}
variable {X' : Cx} {Y' : Cx} {Z' : Cx}

def const (S : Sites J) (p : Cx.Pairing X Y Z) :
    Pairing (Coeffs.const S X) (Coeffs.const S Y) (Coeffs.const S Z) where
  app i := .const (S.obj i) p
  naturality _ := ⟨rfl, rfl, fun _ => fun _ _ _ _ _ _ => rfl⟩

lemma const_app (p : Cx.Pairing X Y Z) (i) : (const S p).app i = .const (S.obj i) p := rfl

lemma bilinear_const [X.Scalar K] [Y.Scalar K] [Z.Scalar K]
    (S : Sites J) {p : Cx.Pairing X Y Z} (h : p.Bilinear K) :
    (const S p).Bilinear K := fun _ _ => h

lemma mapsArrow_const (f : T.Map S) {p : Cx.Pairing X Y Z} {q : Cx.Pairing X' Y' Z'}
    {a b c} (h : p.Maps q a b c) :
    (const S p).MapsArrow (const T q) (.const f a) (.const f b) (.const f c) :=
  fun _ => ⟨rfl, rfl, fun _ => h⟩

lemma maps_const (S : Sites J) {p : Cx.Pairing X Y Z} {q : Cx.Pairing X' Y' Z'}
    {a b c} (h : p.Maps q a b c) :
    (const S p).Maps (const S q) (.const S a) (.const S b) (.const S c) :=
  fun _ _ => h

end Pairing
end OAI.NumberTheory.Transcendence.Coeffs
