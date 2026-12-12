module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Subcomplex
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbQuot
public import OAI.NumberTheory.Transcendence.Geo.Topos.Godement

/-!
# Subcomplexes of complexes of sheaves

`CxSh.Subcomplex` amounts to a family of subcomplexes at stalks that
is open (defines a subsheaf) in each degree.

`A.cx`, `A.quot`, `A.ι`, `A.π`, `A.shortExact`. `A.Stable R` if stable under scalar.
`A.lift`, `A.desc` (and `liftArrow`, `descArrow`).
`f.MapsTo A B`; `f.restrict`, `f.mapQuot`; all as on stalks.
`f.ker`, `f.range`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.CxSh

open Function

variable {S : Site} {T : Site} {V : Site}
variable {X : CxSh S} {Y : CxSh S} {Z : CxSh S} {U : CxSh T} {W : CxSh V}
variable {K L : Type*} [Ring K] [Ring L]

structure Subcomplex (X : CxSh S) where
  stalk (p : S.pt) : (X.stalk p).Subcomplex
  isOpen (i : ℤ) : (X.term i).IsOpenSub (fun p => stalk p i)

namespace Subcomplex

instance : CoeFun X.Subcomplex (fun _ => ∀ p, (X.stalk p).Subcomplex) := ⟨stalk⟩


lemma stalk_injective : Injective (stalk (X := X)) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

@[ext] lemma ext {A B : X.Subcomplex} (h : ∀ p, A p = B p) : A = B :=
  stalk_injective (funext h)

instance : PartialOrder X.Subcomplex := PartialOrder.lift stalk stalk_injective

lemma le_def {A B : X.Subcomplex} : A ≤ B ↔ ∀ p, A p ≤ B p := Iff.rfl

variable (A : X.Subcomplex)

@[implicit_reducible] def cx : CxSh S where
  stalk p := (A p).cx
  sheets i := ((X.term i).sub _ (A.isOpen i)).sheets
  additive i := ((X.term i).sub _ (A.isOpen i)).additive
  d_map h := ((X.d h).restrict (A.isOpen _) (A.isOpen _) (fun p _ => (A p).d_mem h)).map

@[implicit_reducible] def quot : CxSh S where
  stalk p := (A p).quot
  sheets i := ((X.term i).quot _ (A.isOpen i)).sheets
  additive i := ((X.term i).quot _ (A.isOpen i)).additive
  d_map h := ((X.d h).mapQuot (A.isOpen _) (A.isOpen _) (fun p _ => (A p).d_mem h)).map

def ι : A.cx.Hom X :=
  ⟨fun p => (A p).ι, fun i => ((X.term i).subtype _ (A.isOpen i)).map⟩

def π : X.Hom A.quot :=
  ⟨fun p => (A p).π, fun i => ((X.term i).mkQ _ (A.isOpen i)).map⟩

lemma cx_stalk (p) : A.cx.stalk p = (A p).cx := rfl
lemma quot_stalk (p) : A.quot.stalk p = (A p).quot := rfl
lemma ι_app (p) : A.ι.app p = (A p).ι := rfl
lemma π_app (p) : A.π.app p = (A p).π := rfl

lemma shortExact : ShortExact A.ι A.π := fun p => (A p).shortExact

@[simp] lemma π_ι : A.π.comp A.ι = 0 := Hom.ext fun p => (A p).π_ι

lemma ι_injective (p i) : Injective ((A.ι.app p).f i) := (A p).val_injective
lemma π_surjective (p i) : Surjective ((A.π.app p).f i) := (A p).π_surjective

lemma ι_cancel {f g : Y.Hom A.cx} (h : A.ι.comp f = A.ι.comp g) : f = g :=
  Hom.ext fun p => (A p).ι_cancel (congrArg (fun f => Hom.app f p) h)

lemma π_cancel {f g : A.quot.Hom Y} (h : f.comp A.π = g.comp A.π) : f = g :=
  Hom.ext fun p => (A p).π_cancel (congrArg (fun f => Hom.app f p) h)

lemma isGE_cx {b} (h : X.IsGE b) : A.cx.IsGE b :=
  fun p i hi => have := h p i hi; (A.ι_injective p i).subsingleton

lemma isGE_quot {b} (h : X.IsGE b) : A.quot.IsGE b :=
  fun p i hi => have := h p i hi; (A.π_surjective p i).subsingleton

class Stable (A : X.Subcomplex) (K : Type*) [Ring K] [X.Scalar K] : Prop where
  stalk (p : S.pt) : (A p).Stable K

attribute [instance] Stable.stalk

section

variable [X.Scalar K] [A.Stable K]

instance scalarCx : A.cx.Scalar K where
  scalar p := inferInstanceAs ((A p).cx.Scalar K)
  map i r := (((X.smulMap r).term i).restrict (A.isOpen i) (A.isOpen i)
    (fun p _ => (A p).smul_mem r)).map

instance scalarQuot : A.quot.Scalar K where
  scalar p := inferInstanceAs ((A p).quot.Scalar K)
  map i r := (((X.smulMap r).term i).mapQuot (A.isOpen i) (A.isOpen i)
    (fun p _ => (A p).smul_mem r)).map

@[simp] lemma linear_ι : A.ι.Linear K := fun p => (A p).linear_ι
@[simp] lemma linear_π : A.π.Linear K := fun p => (A p).linear_π

end

instance (priority := low) [X.Scalar ℤ] : A.Stable ℤ :=
  ⟨fun _ => inferInstance⟩

/-! ## Lifting and descending -/


def lift (f : Y.Hom X) (h : ∀ p i x, (f.app p).f i x ∈ A p i) : Y.Hom A.cx where
  app p := (A p).lift _ (h p)
  map i := ((f.term i).liftSub (A.isOpen i) (fun p => h p i)).map

@[implicit_reducible]
def liftArrow (f : U.Arrow X) (h : ∀ p i x, (f.app p).f i x ∈ A p i) : U.Arrow A.cx where
  base := f.base
  app p := (A p).lift _ (h p)
  map i := ((f.term i).liftSub (A.isOpen i) (fun p => h p i)).map

def desc (f : X.Hom Y) (h : ∀ p i, ∀ x ∈ A p i, (f.app p).f i x = 0) : A.quot.Hom Y where
  app p := (A p).desc _ (h p)
  map i := ((f.term i).liftQ (A.isOpen i) (fun p _ => h p i _)).map

@[implicit_reducible]
def descArrow (f : X.Arrow U)
    (h : ∀ p i, ∀ x ∈ A (f.base p) i, (f.app p).f i x = 0) : A.quot.Arrow U where
  base := f.base
  app p := (A _).desc _ (h p)
  map i := ((f.term i).liftQ (A.isOpen i) (fun p _ => h p i _)).map

@[simp] lemma ι_lift (f : Y.Hom X) (h) : A.ι.comp (A.lift f h) = f := rfl
@[simp] lemma desc_π (f : X.Hom Y) (h) : (A.desc f h).comp A.π = f := rfl

@[simp] lemma ι_liftArrow (f : U.Arrow X) (h) : A.ι.arrow.comp (A.liftArrow f h) = f :=
  Arrow.ext (Geom.comp_id _) fun _ => .refl _

@[simp] lemma descArrow_π (f : X.Arrow U) (h) : (A.descArrow f h).comp A.π.arrow = f :=
  Arrow.ext (Geom.id_comp _) fun _ => .refl _

variable [X.Scalar K] [A.Stable K]

lemma semilinear_lift [Y.Scalar L] {σ : L →+* K} {f : Y.Hom X} (hf : f.Semilinear σ) (h) :
    (A.lift f h).Semilinear σ :=
  fun p => (A p).semilinear_lift (hf p) _

lemma semilinear_desc [Y.Scalar L] {σ : K →+* L} {f : X.Hom Y} (hf : f.Semilinear σ) (h) :
    (A.desc f h).Semilinear σ :=
  fun p => (A p).semilinear_desc (hf p) _

lemma semilinear_liftArrow [U.Scalar L] {σ : L →+* K} {f : U.Arrow X}
    (hf : f.Semilinear σ) (h) : (A.liftArrow f h).Semilinear σ :=
  fun p => (A p).semilinear_lift (hf p) _

lemma semilinear_descArrow [U.Scalar L] {σ : K →+* L} {f : X.Arrow U}
    (hf : f.Semilinear σ) (h) : (A.descArrow f h).Semilinear σ :=
  fun p => (A _).semilinear_desc (hf p) _

end Subcomplex

/-! ## Restriction -/

namespace Arrow

def MapsTo (f : X.Arrow U) (A : X.Subcomplex) (B : U.Subcomplex) : Prop :=
  ∀ p, (f.app p).MapsTo (A (f.base p)) (B p)

variable {A : X.Subcomplex} {B : U.Subcomplex} {C : W.Subcomplex}

@[implicit_reducible]
def restrict (f : X.Arrow U) (m : f.MapsTo A B) : A.cx.Arrow B.cx where
  base := f.base
  app p := (f.app p).restrict (m p)
  map i := ((f.term i).restrict (A.isOpen i) (B.isOpen i) (fun p _ hx => m p hx)).map

@[implicit_reducible]
def mapQuot (f : X.Arrow U) (m : f.MapsTo A B) : A.quot.Arrow B.quot where
  base := f.base
  app p := (f.app p).mapQuot (m p)
  map i := ((f.term i).mapQuot (A.isOpen i) (B.isOpen i) (fun p _ hx => m p hx)).map

@[simp] lemma ι_restrict (f : X.Arrow U) (m : f.MapsTo A B) :
    B.ι.arrow.comp (f.restrict m) = f.comp A.ι.arrow :=
  ext ((Geom.comp_id f.base).trans (Geom.id_comp _).symm) fun _ => .refl _

@[simp] lemma mapQuot_π (f : X.Arrow U) (m : f.MapsTo A B) :
    (f.mapQuot m).comp A.π.arrow = B.π.arrow.comp f :=
  ext ((Geom.id_comp f.base).trans (Geom.comp_id _).symm) fun _ => .refl _

@[simp] lemma mapsTo_id {A' : X.Subcomplex} : (id X).MapsTo A A' ↔ A ≤ A' := Iff.rfl

@[simp] lemma restrict_id : (id X).restrict (mapsTo_id.mpr (le_refl A)) = id _ := rfl

@[simp] lemma mapQuot_id : (id X).mapQuot (mapsTo_id.mpr (le_refl A)) = id _ :=
  ext rfl fun _ => heq_of_eq Cx.Hom.mapQuot_id

variable {f : X.Arrow U} {g : U.Arrow W}

lemma MapsTo.comp (n : g.MapsTo B C) (m : f.MapsTo A B) : (g.comp f).MapsTo A C :=
  fun p => (n p).comp (m _)

lemma restrict_comp (n : g.MapsTo B C) (m : f.MapsTo A B) :
    (g.restrict n).comp (f.restrict m) = (g.comp f).restrict (n.comp m) := rfl

lemma mapQuot_comp (n : g.MapsTo B C) (m : f.MapsTo A B) :
    (g.mapQuot n).comp (f.mapQuot m) = (g.comp f).mapQuot (n.comp m) :=
  ext rfl fun _ => heq_of_eq (Cx.Hom.mapQuot_comp (n _) (m _))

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
  map i := ((f.term i).restrict (A.isOpen i) (B.isOpen i) (fun p _ hx => m p hx)).map

def mapQuot (f : X.Hom Y) (m : f.MapsTo A B) : A.quot.Hom B.quot where
  app p := (f.app p).mapQuot (m p)
  map i := ((f.term i).mapQuot (A.isOpen i) (B.isOpen i) (fun p _ hx => m p hx)).map

@[simp] lemma ι_restrict (f : X.Hom Y) (m : f.MapsTo A B) :
    B.ι.comp (f.restrict m) = f.comp A.ι := rfl

@[simp] lemma mapQuot_π (f : X.Hom Y) (m : f.MapsTo A B) :
    (f.mapQuot m).comp A.π = B.π.comp f := rfl

@[simp] lemma mapsTo_id {A' : X.Subcomplex} : (id X).MapsTo A A' ↔ A ≤ A' := Iff.rfl

@[simp] lemma restrict_id : (id X).restrict (mapsTo_id.mpr (le_refl A)) = id _ := rfl

@[simp] lemma mapQuot_id : (id X).mapQuot (mapsTo_id.mpr (le_refl A)) = id _ :=
  ext fun _ => Cx.Hom.mapQuot_id

variable {f : X.Hom Y} {g : Y.Hom Z}

lemma MapsTo.comp (n : g.MapsTo B C) (m : f.MapsTo A B) : (g.comp f).MapsTo A C :=
  fun p => (n p).comp (m _)

lemma restrict_comp (n : g.MapsTo B C) (m : f.MapsTo A B) :
    (g.restrict n).comp (f.restrict m) = (g.comp f).restrict (n.comp m) := rfl

lemma mapQuot_comp (n : g.MapsTo B C) (m : f.MapsTo A B) :
    (g.mapQuot n).comp (f.mapQuot m) = (g.comp f).mapQuot (n.comp m) :=
  ext fun _ => (Cx.Hom.mapQuot_comp (n _) (m _))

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

def pull (A : X.Subcomplex) (f : Geom T S) : (f.pullCx X).Subcomplex :=
  ⟨fun p => A (f p), fun i => (A.isOpen i).pull f⟩

@[simp] lemma pull_stalk (A : X.Subcomplex) (f : Geom T S) (p) : A.pull f p = A (f p) := rfl

instance (A : X.Subcomplex) [X.Scalar K] [A.Stable K] (f : Geom T S) :
    (A.pull f).Stable K :=
  ⟨fun p => inferInstanceAs ((A (f p)).Stable K)⟩

def map (A : X.Subcomplex) (f : X.Hom Y) : Y.Subcomplex :=
  ⟨fun p => (A p).map (f.app p), fun i => (A.isOpen i).image (f.map i)⟩

def comap (B : Y.Subcomplex) (f : X.Hom Y) : X.Subcomplex :=
  ⟨fun p => (B p).comap (f.app p), fun i => (B.isOpen i).preimage (f.map i)⟩

@[simp] lemma map_stalk (A : X.Subcomplex) (f : X.Hom Y) (p) :
    A.map f p = (A p).map (f.app p) := rfl

@[simp] lemma comap_stalk (B : Y.Subcomplex) (f : X.Hom Y) (p) :
    B.comap f p = (B p).comap (f.app p) := rfl

lemma stable_map (A : X.Subcomplex) [X.Scalar K] [Y.Scalar K] [A.Stable K]
    {f : X.Hom Y} (hf : f.Linear K) : (A.map f).Stable K :=
  ⟨fun p => (A p).stable_map (hf p)⟩

lemma stable_comap (B : Y.Subcomplex) [X.Scalar K] [Y.Scalar L] [B.Stable L]
    {f : X.Hom Y} {σ : K →+* L} (hf : f.Semilinear σ) : (B.comap f).Stable K :=
  ⟨fun p => (B p).stable_comap (hf p)⟩

end Subcomplex

namespace Hom

variable (f : X.Hom Y)

def ker : X.Subcomplex :=
  ⟨fun p => (f.app p).ker, fun i => (f.term i).kernel_open⟩

def range : Y.Subcomplex :=
  ⟨fun p => (f.app p).range, fun i => (f.term i).range_open⟩

@[simp] lemma ker_stalk (p) : f.ker p = (f.app p).ker := rfl
@[simp] lemma range_stalk (p) : f.range p = (f.app p).range := rfl

@[simp] lemma comp_ker : f.comp f.ker.ι = 0 :=
  ext fun p => (f.app p).comp_ker

@[simp] lemma range_comp : f.range.π.comp f = 0 := by
  ext p i x
  exact ((f.app p).range.π_eq_zero _).mpr ⟨x, rfl⟩

lemma shortExact_ker (hf : ∀ p i, Surjective ((f.app p).f i)) :
    ShortExact f.ker.ι f :=
  fun p => (f.app p).shortExact_ker (hf p)

lemma shortExact_range (hf : ∀ p i, Injective ((f.app p).f i)) :
    ShortExact f f.range.π :=
  fun p => (f.app p).shortExact_range (hf p)

lemma Semilinear.stable_ker [X.Scalar K] [Y.Scalar L]
    {f : X.Hom Y} {σ : K →+* L} (hf : f.Semilinear σ) : f.ker.Stable K :=
  ⟨fun p => (hf p).stable_ker⟩

lemma Linear.stable_range [X.Scalar K] [Y.Scalar K]
    {f : X.Hom Y} (hf : f.Linear K) : f.range.Stable K := by
  constructor
  intro p
  rw [range_stalk, Cx.Hom.range_eq]
  exact Cx.Subcomplex.stable_map _ (hf p)

instance [X.Scalar K] [Y.Scalar K] [h : Fact (f.Linear K)] : f.ker.Stable K :=
  h.out.semi.stable_ker

instance [X.Scalar K] [Y.Scalar K] [h : Fact (f.Linear K)] : f.range.Stable K :=
  h.out.stable_range

end Hom

end OAI.NumberTheory.Transcendence.CxSh
