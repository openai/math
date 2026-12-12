module

public import OAI.NumberTheory.Transcendence.Geo.Topos.Pull
public import OAI.NumberTheory.Transcendence.Geo.Topos.Trunc

/-!
# Subcomplexes of a coefficient system

`Coeffs.Subcomplex`, `A.cx`, `A.quot`, `A.ι`, `A.π`, `A.Stable K`.
`f.MapsTo`, `f.restrict`, `f.mapQuot`.
Objectwise constructions mirroring `Topos.Subcomplex`.

`X.truncLE`, `X.cut`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory Function

namespace CxSh.Arrow

variable {S : Site} {T : Site} {X : CxSh S} {Y : CxSh T}
  {A : X.Subcomplex} {B : Y.Subcomplex}

lemma restrict_congr {f g : X.Arrow Y} (e : f = g) (m : f.MapsTo A B) (n) :
    f.restrict m = g.restrict n := by cases e; rfl

lemma mapQuot_congr {f g : X.Arrow Y} (e : f = g) (m : f.MapsTo A B) (n) :
    f.mapQuot m = g.mapQuot n := by cases e; rfl

end CxSh.Arrow

namespace Coeffs

variable {I : Type*} {J : Type*} [Category* I] [Category* J]
  {S : Sites J} {T : Sites J} {V : Sites J}
  {X : Coeffs S} {Y : Coeffs S} {Z : Coeffs S} {U : Coeffs T} {W : Coeffs V}
  {K : Type*} {L : Type*} [Ring K] [Ring L]

structure Subcomplex (X : Coeffs S) where
  obj (i : J) : (X.obj i).Subcomplex
  mapsTo {i j : J} (e : i ⟶ j) : (X.map e).MapsTo (obj j) (obj i)

namespace Subcomplex

instance : CoeFun X.Subcomplex (fun _ => ∀ i, (X.obj i).Subcomplex) := ⟨obj⟩

lemma obj_injective : Injective (obj (X := X)) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

@[ext] lemma ext {A B : X.Subcomplex} (h : ∀ i, A i = B i) : A = B :=
  obj_injective (funext h)

instance : PartialOrder X.Subcomplex := PartialOrder.lift obj obj_injective

lemma le_def {A B : X.Subcomplex} : A ≤ B ↔ ∀ i, A i ≤ B i := Iff.rfl

variable (A : X.Subcomplex)

@[implicit_reducible]
def cx : Coeffs S where
  obj i := (A i).cx
  move e := ((X.map e).restrict (A.mapsTo e)).hom
  move_id i := (CxSh.Arrow.restrict_congr (X.map_id i) (A.mapsTo _) _).trans
    CxSh.Arrow.restrict_id
  move_comp e e' := (CxSh.Arrow.restrict_congr (X.map_comp e e') (A.mapsTo _) _).trans
    (CxSh.Arrow.restrict_comp (A.mapsTo e) (A.mapsTo e')).symm

lemma cx_map {i j} (e : i ⟶ j) :
    A.cx.map e = (X.map e).restrict (A.mapsTo e) := rfl

@[implicit_reducible]
def quot : Coeffs S where
  obj i := (A i).quot
  move e := ((X.map e).mapQuot (A.mapsTo e)).hom
  move_id i := (CxSh.Arrow.mapQuot_congr (X.map_id i) (A.mapsTo _) _).trans
    CxSh.Arrow.mapQuot_id
  move_comp e e' := (CxSh.Arrow.mapQuot_congr (X.map_comp e e') (A.mapsTo _) _).trans
    (CxSh.Arrow.mapQuot_comp (A.mapsTo e) (A.mapsTo e')).symm

lemma quot_map {i j} (e : i ⟶ j) :
    A.quot.map e = (X.map e).mapQuot (A.mapsTo e) := rfl

def ι : A.cx.Hom X :=
  .ofSquare (fun i => (A i).ι) fun e => ((X.map e).ι_restrict (A.mapsTo e)).symm

def π : X.Hom A.quot :=
  .ofSquare (fun i => (A i).π) fun e => (X.map e).mapQuot_π (A.mapsTo e)

lemma cx_obj (p) : A.cx.obj p = (A p).cx := rfl
lemma quot_obj (p) : A.quot.obj p = (A p).quot := rfl
lemma ι_app (p) : A.ι.app p = (A p).ι := rfl
lemma π_app (p) : A.π.app p = (A p).π := rfl

@[simp] lemma π_ι : A.π.comp A.ι = 0 := Hom.ext fun p => (A p).π_ι

lemma ι_cancel {f g : Y.Hom A.cx} (h : A.ι.comp f = A.ι.comp g) : f = g :=
  Hom.ext fun p => (A p).ι_cancel (congrArg (fun f => Hom.app f p) h)

lemma π_cancel {f g : A.quot.Hom Y} (h : f.comp A.π = g.comp A.π) : f = g :=
  Hom.ext fun p => (A p).π_cancel (congrArg (fun f => Hom.app f p) h)

class Stable (A : X.Subcomplex) (K : Type*) [Ring K] [X.Scalar K] : Prop where
  obj (p : J) : (A p).Stable K

attribute [instance] Stable.obj

section

variable [X.Scalar K] [A.Stable K]

instance scalarCx : A.cx.Scalar K where
  scalar p := inferInstanceAs ((A p).cx.Scalar K)
  linear e := (X.linear_map e).restrict (A.mapsTo e)

instance scalarQuot : A.quot.Scalar K where
  scalar p := inferInstanceAs ((A p).quot.Scalar K)
  linear e := (X.linear_map e).mapQuot (A.mapsTo e)

@[simp] lemma linear_ι : A.ι.Linear K := fun p => (A p).linear_ι
@[simp] lemma linear_π : A.π.Linear K := fun p => (A p).linear_π

end

instance (priority := low) [X.Scalar ℤ] : A.Stable ℤ :=
  ⟨fun _ => inferInstance⟩

end Subcomplex

/-! ## Restriction -/

namespace Arrow

def MapsTo (f : X.Arrow U) (A : X.Subcomplex) (B : U.Subcomplex) : Prop :=
  ∀ p, (f.app p).MapsTo (A p) (B p)

variable {A : X.Subcomplex} {B : U.Subcomplex} {C : W.Subcomplex}

@[implicit_reducible]
def restrict (f : X.Arrow U) (m : f.MapsTo A B) : A.cx.Arrow B.cx where
  app p := (f.app p).restrict (m p)
  naturality e := by
    rw [Subcomplex.cx_map, Subcomplex.cx_map, CxSh.Arrow.restrict_comp,
      CxSh.Arrow.restrict_comp]
    apply CxSh.Arrow.restrict_congr (f.naturality e)

@[implicit_reducible]
def mapQuot (f : X.Arrow U) (m : f.MapsTo A B) : A.quot.Arrow B.quot where
  app p := (f.app p).mapQuot (m p)
  naturality e := by
    rw [Subcomplex.quot_map, Subcomplex.quot_map, CxSh.Arrow.mapQuot_comp,
      CxSh.Arrow.mapQuot_comp]
    apply CxSh.Arrow.mapQuot_congr (f.naturality e)

@[simp] lemma ι_restrict (f : X.Arrow U) (m : f.MapsTo A B) :
    B.ι.arrow.comp (f.restrict m) = f.comp A.ι.arrow :=
  Arrow.ext (funext fun i => (f.app i).ι_restrict (m i))

@[simp] lemma mapQuot_π (f : X.Arrow U) (m : f.MapsTo A B) :
    (f.mapQuot m).comp A.π.arrow = B.π.arrow.comp f :=
  Arrow.ext (funext fun i => (f.app i).mapQuot_π (m i))

@[simp] lemma mapsTo_id {A' : X.Subcomplex} : (id X).MapsTo A A' ↔ A ≤ A' := Iff.rfl

@[simp] lemma restrict_id : (id X).restrict (mapsTo_id.mpr (le_refl A)) = id _ := rfl

@[simp] lemma mapQuot_id : (id X).mapQuot (mapsTo_id.mpr (le_refl A)) = id _ :=
  Arrow.ext (funext fun _ => CxSh.Arrow.mapQuot_id)

variable {f : X.Arrow U} {g : U.Arrow W}

lemma MapsTo.comp (n : g.MapsTo B C) (m : f.MapsTo A B) : (g.comp f).MapsTo A C :=
  fun p => (n p).comp (m p)

lemma restrict_comp (n : g.MapsTo B C) (m : f.MapsTo A B) :
    (g.restrict n).comp (f.restrict m) = (g.comp f).restrict (n.comp m) := rfl

lemma mapQuot_comp (n : g.MapsTo B C) (m : f.MapsTo A B) :
    (g.mapQuot n).comp (f.mapQuot m) = (g.comp f).mapQuot (n.comp m) :=
  Arrow.ext (funext fun p => CxSh.Arrow.mapQuot_comp (n p) (m p))

variable [X.Scalar K] [A.Stable K]

section

variable [U.Scalar L] [B.Stable L] {σ : K →+* L}

lemma Semilinear.restrict (hf : f.Semilinear σ) (m : f.MapsTo A B) :
    (f.restrict m).Semilinear σ :=
  fun p => (hf p).restrict (m p)

lemma Semilinear.mapQuot (hf : f.Semilinear σ) (m : f.MapsTo A B) :
    (f.mapQuot m).Semilinear σ :=
  fun p => (hf p).mapQuot (m p)

end

variable [U.Scalar K] [B.Stable K]

lemma Linear.restrict (hf : f.Linear K) (m : f.MapsTo A B) :
    (f.restrict m).Linear K := hf.semi.restrict m

lemma Linear.mapQuot (hf : f.Linear K) (m : f.MapsTo A B) :
    (f.mapQuot m).Linear K := hf.semi.mapQuot m

end Arrow

namespace Hom

def MapsTo (f : X.Hom Y) (A : X.Subcomplex) (B : Y.Subcomplex) : Prop :=
  ∀ p, (f.app p).MapsTo (A p) (B p)

variable {A : X.Subcomplex} {B : Y.Subcomplex} {C : Z.Subcomplex}

def restrict (f : X.Hom Y) (m : f.MapsTo A B) : A.cx.Hom B.cx where
  app p := (f.app p).restrict (m p)
  commute e p := eq_of_heq (CxSh.Arrow.app_heq_of_eq ((f.arrow.restrict m).naturality e) p)

def mapQuot (f : X.Hom Y) (m : f.MapsTo A B) : A.quot.Hom B.quot where
  app p := (f.app p).mapQuot (m p)
  commute e p := eq_of_heq (CxSh.Arrow.app_heq_of_eq ((f.arrow.mapQuot m).naturality e) p)

@[simp] lemma ι_restrict (f : X.Hom Y) (m : f.MapsTo A B) :
    B.ι.comp (f.restrict m) = f.comp A.ι := rfl

@[simp] lemma mapQuot_π (f : X.Hom Y) (m : f.MapsTo A B) :
    (f.mapQuot m).comp A.π = B.π.comp f := rfl

@[simp] lemma mapsTo_id {A' : X.Subcomplex} : (id X).MapsTo A A' ↔ A ≤ A' := Iff.rfl

@[simp] lemma restrict_id : (id X).restrict (mapsTo_id.mpr (le_refl A)) = id _ := rfl

@[simp] lemma mapQuot_id : (id X).mapQuot (mapsTo_id.mpr (le_refl A)) = id _ :=
  ext fun _ => CxSh.Hom.mapQuot_id

variable {f : X.Hom Y} {g : Y.Hom Z}

lemma MapsTo.comp (n : g.MapsTo B C) (m : f.MapsTo A B) : (g.comp f).MapsTo A C :=
  fun p => (n p).comp (m p)

lemma restrict_comp (n : g.MapsTo B C) (m : f.MapsTo A B) :
    (g.restrict n).comp (f.restrict m) = (g.comp f).restrict (n.comp m) := rfl

lemma mapQuot_comp (n : g.MapsTo B C) (m : f.MapsTo A B) :
    (g.mapQuot n).comp (f.mapQuot m) = (g.comp f).mapQuot (n.comp m) :=
  ext fun _ => (CxSh.Hom.mapQuot_comp (n _) (m _))

variable [X.Scalar K] [A.Stable K]

section

variable [Y.Scalar L] [B.Stable L] {σ : K →+* L}

lemma Semilinear.restrict (hf : f.Semilinear σ) (m : f.MapsTo A B) :
    (f.restrict m).Semilinear σ :=
  fun p => (hf p).restrict (m p)

lemma Semilinear.mapQuot (hf : f.Semilinear σ) (m : f.MapsTo A B) :
    (f.mapQuot m).Semilinear σ :=
  fun p => (hf p).mapQuot (m p)

end

variable [Y.Scalar K] [B.Stable K]

lemma Linear.restrict (hf : f.Linear K) (m : f.MapsTo A B) :
    (f.restrict m).Linear K := hf.semi.restrict m

lemma Linear.mapQuot (hf : f.Linear K) (m : f.MapsTo A B) :
    (f.mapQuot m).Linear K := hf.semi.mapQuot m

end Hom

namespace Subcomplex

variable {A A' A'' : X.Subcomplex}

def inclusion (h : A ≤ A') : A.cx.Hom A'.cx :=
  (Hom.id X).restrict (Hom.mapsTo_id.mpr h)

def projection (h : A ≤ A') : A.quot.Hom A'.quot :=
  (Hom.id X).mapQuot (Hom.mapsTo_id.mpr h)

@[simp] lemma ι_inclusion (h : A ≤ A') : A'.ι.comp (inclusion h) = A.ι := rfl
@[simp] lemma projection_π (h : A ≤ A') : (projection h).comp A.π = A'.π := rfl

@[simp] lemma inclusion_refl : inclusion (le_refl A) = Hom.id _ := rfl
@[simp] lemma projection_refl : projection (le_refl A) = Hom.id _ := Hom.mapQuot_id

@[simp] lemma inclusion_comp (h : A ≤ A') (h' : A' ≤ A'') :
    (inclusion h').comp (inclusion h) = inclusion (h.trans h') := rfl

@[simp] lemma projection_comp (h : A ≤ A') (h' : A' ≤ A'') :
    (projection h').comp (projection h) = projection (h.trans h') :=
  A.π_cancel (by simp [Hom.comp_assoc])

@[simp] lemma linear_inclusion [X.Scalar K] [A.Stable K] [A'.Stable K] (h : A ≤ A') :
    (inclusion h).Linear K := Hom.linear_id.restrict _

@[simp] lemma linear_projection [X.Scalar K] [A.Stable K] [A'.Stable K] (h : A ≤ A') :
    (projection h).Linear K := Hom.linear_id.mapQuot _

@[implicit_reducible] def pre (A : X.Subcomplex) (F : I ⥤ J) :
    (X.pre F).Subcomplex where
  obj i := A (F.obj i)
  mapsTo e := A.mapsTo (F.map e)

instance (A : X.Subcomplex) [X.Scalar K] [A.Stable K] (F : I ⥤ J) :
    (A.pre F).Stable K where
  obj i := inferInstanceAs ((A (F.obj i)).Stable K)

@[implicit_reducible] def comap (B : Y.Subcomplex) (f : X.Hom Y) : X.Subcomplex where
  obj i := (B i).comap (f.app i)
  mapsTo {i j} e p _ x hx := by
    change ((f.app i).app p).f _ ((X.atPt e p).f _ x) ∈ B i p _
    rw [← f.commute_apply]
    apply B.mapsTo e p hx

lemma comap_obj (B : Y.Subcomplex) (f : X.Hom Y) (i) :
    B.comap f i = (B i).comap (f.app i) := rfl

lemma stable_comap (B : Y.Subcomplex) [X.Scalar K] [Y.Scalar L] [B.Stable L]
    {f : X.Hom Y} {σ : K →+* L} (hf : f.Semilinear σ) : (B.comap f).Stable K :=
  ⟨fun i => (B i).stable_comap (hf i)⟩

instance [X.Scalar K] [A.Stable K] [A'.Stable K] : (A.comap A'.ι).Stable K :=
  A.stable_comap A'.linear_ι.semi

end Subcomplex

/-! ## Truncations -/

@[implicit_reducible] def truncLE (X : Coeffs S) (n : ℤ) : X.Subcomplex where
  obj i := (X.obj i).truncLE n
  mapsTo e := CxSh.truncLE.mapsTo (X.map e) n

namespace truncLE

lemma obj (X : Coeffs S) (n : ℤ) (i) :
    X.truncLE n i = (X.obj i).truncLE n := rfl

instance [X.Scalar K] (n : ℤ) : (X.truncLE n).Stable K where
  obj i := inferInstanceAs (((X.obj i).truncLE n).Stable K)

lemma mapsTo (f : X.Arrow U) (n : ℤ) :
    f.MapsTo (X.truncLE n) (U.truncLE n) :=
  fun i => CxSh.truncLE.mapsTo (f.app i) n

lemma mapsTo' (f : X.Hom Y) (n : ℤ) :
    f.MapsTo (X.truncLE n) (Y.truncLE n) :=
  mapsTo f.arrow n

end truncLE

@[implicit_reducible] def cut (X : Coeffs S) (n : ℤ) : X.Subcomplex where
  obj i := (X.obj i).cut n
  mapsTo e := CxSh.cut.mapsTo (X.map e) n

namespace cut

lemma obj (X : Coeffs S) (n : ℤ) (i) :
    X.cut n i = (X.obj i).cut n := rfl

instance [X.Scalar K] (n : ℤ) : (X.cut n).Stable K where
  obj i := inferInstanceAs (((X.obj i).cut n).Stable K)

lemma mapsTo (f : X.Arrow U) (n : ℤ) :
    f.MapsTo (X.cut n) (U.cut n) :=
  fun i => CxSh.cut.mapsTo (f.app i) n

lemma mapsTo' (f : X.Hom Y) (n : ℤ) :
    f.MapsTo (X.cut n) (Y.cut n) :=
  mapsTo f.arrow n

end cut

@[implicit_reducible] def truncGEKer (X : Coeffs S) (n : ℤ) : X.Subcomplex where
  obj i := (X.obj i).truncGEKer n
  mapsTo e := CxSh.truncGEKer.mapsTo (X.map e) n

namespace truncGEKer

lemma obj (X : Coeffs S) (n : ℤ) (i) :
    X.truncGEKer n i = (X.obj i).truncGEKer n := rfl

instance [X.Scalar K] (n : ℤ) : (X.truncGEKer n).Stable K where
  obj i := inferInstanceAs (((X.obj i).truncGEKer n).Stable K)

lemma mapsTo (f : X.Arrow U) (n : ℤ) :
    f.MapsTo (X.truncGEKer n) (U.truncGEKer n) :=
  fun i => CxSh.truncGEKer.mapsTo (f.app i) n

lemma mapsTo' (f : X.Hom Y) (n : ℤ) :
    f.MapsTo (X.truncGEKer n) (Y.truncGEKer n) :=
  mapsTo f.arrow n

end truncGEKer

lemma truncLE.mono {m n : ℤ} (h : m ≤ n) : X.truncLE m ≤ X.truncLE n :=
  fun _ => CxSh.truncLE.mono h

lemma cut.antitone {m n : ℤ} (h : m ≤ n) : X.cut n ≤ X.cut m :=
  fun _ => CxSh.cut.antitone h

abbrev truncGE (X : Coeffs S) (n : ℤ) : Coeffs S := (X.truncGEKer n).quot

end Coeffs
end OAI.NumberTheory.Transcendence
