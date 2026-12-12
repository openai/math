module

public import OAI.NumberTheory.Transcendence.Geo.Topos.Diagram
public import OAI.NumberTheory.Transcendence.Geo.Topos.Linear

/-!
# Scalar actions on coefficient systems

Mirrors `CxSh.Scalar`, `Linear`, `Semilinear`.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Coeffs

open CategoryTheory

variable {J I : Type*} [Category* J] [Category* I]
variable {S : Sites J} {T : Sites J} {R : Sites J}
variable {K L M : Type*} [Ring K] [Ring L] [Ring M]

class Scalar (A : Coeffs S) (K : Type*) [Ring K] where
  [scalar (i : J) : (A.obj i).Scalar K]
  linear {i j} (f : i ⟶ j) : (A.map f).Linear K

attribute [implicit_reducible] Scalar.scalar
attribute [instance low] Scalar.scalar

section

variable (A : Coeffs S)

@[implicit_reducible] def scalarInt : A.Scalar ℤ where
  scalar _ := CxSh.scalarInt _
  linear _ := CxSh.Arrow.linear_int _

@[simp] lemma linear_map [A.Scalar K] {i j} (f : i ⟶ j) : (A.map f).Linear K :=
  Scalar.linear f

@[simp] lemma linear_move [A.Scalar K] {i j} (f : i ⟶ j) : (A.move f).Linear K :=
  A.linear_map f

@[simp] lemma linear_atPt [A.Scalar K] {i j} (f : i ⟶ j) (p) : (A.atPt f p).Linear K :=
  A.linear_map f p

@[implicit_reducible] def compHom [A.Scalar L] (σ : K →+* L) : A.Scalar K where
  scalar _ := CxSh.compHom _ σ
  linear f p i r x := A.linear_map f p i (σ r) x

instance (S : Sites J) (X : Cx) [X.Scalar K] : (const S X).Scalar K where
  scalar i := inferInstanceAs ((CxSh.const (S.obj i) X).Scalar K)
  linear _ _ _ _ _ := rfl

variable [A.Scalar K]

instance (F : I ⥤ J) : (A.pre F).Scalar K where
  scalar i := inferInstanceAs ((A.obj (F.obj i)).Scalar K)
  linear f := A.linear_map (F.map f)

def smulMap (r : K) : A.Hom A where
  app _ := CxSh.smulMap _ r
  commute f p := by ext i x; exact A.linear_atPt f p i r x

@[simp] lemma smulMap_app (r : K) (i) : (A.smulMap r).app i = (A.obj i).smulMap r := rfl

end

namespace Arrow

variable {A : Coeffs T} {B : Coeffs S} {C : Coeffs R}

def Semilinear (u : A.Arrow B) (σ : K →+* L)
    [A.Scalar K] [B.Scalar L] : Prop :=
  ∀ i, (u.app i).Semilinear σ

def Linear (u : A.Arrow B) (K : Type*) [Ring K]
    [A.Scalar K] [B.Scalar K] : Prop :=
  ∀ i, (u.app i).Linear K

variable {u : A.Arrow B} {v : B.Arrow C}

section
variable [A.Scalar K] [B.Scalar L] {σ : K →+* L}

lemma Semilinear.pre (h : u.Semilinear σ) (F : I ⥤ J) :
    (u.pre F).Semilinear σ := fun i => h (F.obj i)

lemma Semilinear.comp [C.Scalar M] {τ : L →+* M} {ρ : K →+* M}
    [RingHomCompTriple σ τ ρ] (hv : v.Semilinear τ) (hu : u.Semilinear σ) :
    (v.comp u).Semilinear ρ :=
  fun i => (hv i).comp (hu i)

end

section
variable [A.Scalar K] [B.Scalar K]

lemma Linear.semi (h : u.Linear K) : u.Semilinear (RingHom.id K) := h

lemma Linear.pre (h : u.Linear K) (F : I ⥤ J) :
    (u.pre F).Linear K := fun i => h (F.obj i)

lemma Linear.comp [C.Scalar K] (hv : v.Linear K) (hu : u.Linear K) :
    (v.comp u).Linear K := hv.semi.comp hu.semi

@[simp] lemma linear_id : (id A).Linear K := fun _ => CxSh.Arrow.linear_id

end

attribute [local instance] scalarInt
lemma linear_int (u : A.Arrow B) : u.Linear ℤ := fun i => (u.app i).linear_int

end Arrow

namespace Hom

variable {A : Coeffs S} {B : Coeffs S} {C : Coeffs S}

def Semilinear (u : A.Hom B) (σ : K →+* L)
    [A.Scalar K] [B.Scalar L] : Prop :=
  ∀ i, (u.app i).Semilinear σ

def Linear (u : A.Hom B) (K : Type*) [Ring K]
    [A.Scalar K] [B.Scalar K] : Prop :=
  ∀ i, (u.app i).Linear K

variable {u w : A.Hom B} {v : B.Hom C}

section
variable [A.Scalar K] [B.Scalar L] {σ : K →+* L}

lemma Semilinear.arrow (h : u.Semilinear σ) : u.arrow.Semilinear σ := h

lemma Semilinear.pre (h : u.Semilinear σ) (F : I ⥤ J) :
    (u.pre F).Semilinear σ := fun i => h (F.obj i)

lemma Semilinear.comp [C.Scalar M] {τ : L →+* M} {ρ : K →+* M}
    [RingHomCompTriple σ τ ρ] (hv : v.Semilinear τ) (hu : u.Semilinear σ) :
    (v.comp u).Semilinear ρ := fun i => (hv i).comp (hu i)

lemma Semilinear.add (hu : u.Semilinear σ) (hw : w.Semilinear σ) : (u+w).Semilinear σ :=
  fun i => (hu i).add (hw i)

lemma Semilinear.neg (hu : u.Semilinear σ) : (-u).Semilinear σ :=
  fun i => (hu i).neg

@[simp] lemma semilinear_zero : (0 : A.Hom B).Semilinear σ := fun _ => CxSh.Hom.semilinear_zero

end

section
variable [A.Scalar K] [B.Scalar K]

lemma Linear.semi (h : u.Linear K) : u.Semilinear (RingHom.id K) := h

lemma Linear.arrow (h : u.Linear K) : u.arrow.Linear K := h

lemma Linear.pre (h : u.Linear K) (F : I ⥤ J) :
    (u.pre F).Linear K := fun i => h (F.obj i)

lemma Linear.comp [C.Scalar K] (hv : v.Linear K) (hu : u.Linear K) :
    (v.comp u).Linear K := hv.semi.comp hu.semi

@[simp] lemma linear_id : (id A).Linear K := fun _ => CxSh.Hom.linear_id

lemma Linear.add (hu : u.Linear K) (hw : w.Linear K) : (u+w).Linear K :=
  hu.semi.add hw.semi

lemma Linear.neg (hu : u.Linear K) : (-u).Linear K := hu.semi.neg

@[simp] lemma linear_zero : (0 : A.Hom B).Linear K := fun _ => CxSh.Hom.linear_zero

end

attribute [local instance] scalarInt
lemma linear_int (u : A.Hom B) : u.Linear ℤ := fun i => (u.app i).linear_int

end Hom

section

variable {X : Cx} {Y : Cx} {u : X ⟶ₖ Y} {σ : K →+* L}

lemma Arrow.semilinear_const [X.Scalar K] [Y.Scalar L] (g : T.Map S)
    (hu : u.Semilinear σ) : (Arrow.const g u).Semilinear σ := fun _ _ => hu

lemma Arrow.linear_const [X.Scalar K] [Y.Scalar K] (g : T.Map S)
    (hu : u.Linear K) : (Arrow.const g u).Linear K := fun _ _ => hu

lemma Hom.semilinear_const [X.Scalar K] [Y.Scalar L] (S : Sites J)
    (hu : u.Semilinear σ) : (Hom.const S u).Semilinear σ := fun _ _ => hu

lemma Hom.linear_const [X.Scalar K] [Y.Scalar K] (S : Sites J)
    (hu : u.Linear K) : (Hom.const S u).Linear K := fun _ _ => hu

end

@[simp] lemma linear_preMap (A : Coeffs S) [A.Scalar K]
    {F G : I ⥤ J} (η : F ⟶ G) : (A.preMap η).Linear K :=
  fun _ => A.linear_map _

end OAI.NumberTheory.Transcendence.Coeffs
