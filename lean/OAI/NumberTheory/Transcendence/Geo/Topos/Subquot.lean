module

public import OAI.NumberTheory.Transcendence.Geo.Topos.SubcomplexDiagram
public import OAI.NumberTheory.Transcendence.Geo.Cx.Subquot

/-!
# Quotient of a subcomplex by another (sheaf version)

`A.subquot A'`, `A.πsq A'`, `f.subquot`, `shortExact_subquot`, as
in `Cx.Subquot`. Here for `CxSh` and `Coeffs`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory

variable {J : Type*} [Category* J]

namespace CxSh

variable {S : Site} {X : CxSh S}

variable {K : Type*} {L : Type*} [Ring K] [Ring L]

namespace Subcomplex

variable (A A' : X.Subcomplex)

/-- `A.subquot A'` is `A/A'` when `A' ≤ A`, and `A/(A'∩A)` in general. -/
abbrev subquot := (A'.comap A.ι).quot

abbrev πsq : A.cx.Hom (A.subquot A') := (A'.comap A.ι).π

instance [X.Scalar K] [A.Stable K] [A'.Stable K] : (A'.comap A.ι).Stable K :=
  A'.stable_comap A.linear_ι.semi

lemma linear_πsq [X.Scalar K] [A.Stable K] [A'.Stable K] :
    (A.πsq A').Linear K := linear_π _

lemma subquot_stalk (p) : (A.subquot A').stalk p = (A p).subquot (A' p) := rfl

lemma πsq_app (p) : (A.πsq A').app p = (A p).πsq (A' p) := rfl

variable {A A'}

lemma shortExact_subquot (h : A' ≤ A) :
    ShortExact (inclusion h) (A.πsq A') :=
  fun p => Cx.Subcomplex.shortExact_subquot (h p)

end Subcomplex

namespace Hom

variable {Y : CxSh S} {Z : CxSh S}

variable {A A' : X.Subcomplex} {B B' : Y.Subcomplex} {C C' : Z.Subcomplex}
  {f : X.Hom Y} {g : Y.Hom Z}

lemma MapsTo.comap_ι (m : f.MapsTo A B) (m' : f.MapsTo A' B') :
    (f.restrict m).MapsTo (A'.comap A.ι) (B'.comap B.ι) :=
  fun p => (m p).comap_ι (m' p)

@[implicit_reducible]
def subquot (f : X.Hom Y) (m : f.MapsTo A B) (m' : f.MapsTo A' B') :
    (A.subquot A').Hom (B.subquot B') :=
  (f.restrict m).mapQuot (m.comap_ι m')

lemma subquot_app (m : f.MapsTo A B) (m' : f.MapsTo A' B') (p) :
    (f.subquot m m').app p = (f.app p).subquot (m p) (m' p) := rfl

lemma subquot_id :
    (id X).subquot (mapsTo_id.mpr (le_refl A)) (mapsTo_id.mpr (le_refl A')) = id _ :=
  mapQuot_id

lemma subquot_comp (n : g.MapsTo B C) (n' : g.MapsTo B' C')
    (m : f.MapsTo A B) (m' : f.MapsTo A' B') :
    (g.subquot n n').comp (f.subquot m m') =
      (g.comp f).subquot (n.comp m) (n'.comp m') :=
  mapQuot_comp (n.comap_ι n') (m.comap_ι m')

lemma subquot_πsq (m : f.MapsTo A B) (m' : f.MapsTo A' B') :
    (f.subquot m m').comp (A.πsq A') = (B.πsq B').comp (f.restrict m) :=
  mapQuot_π _ _

lemma qiso_subquot {m : f.MapsTo A B} {m' : f.MapsTo A' B'}
    (a : A' ≤ A) (b : B' ≤ B)
    (h : (f.restrict m).Qiso) (h' : (f.restrict m').Qiso) :
    (f.subquot m m').Qiso :=
  fun p => Cx.Hom.qiso_subquot (m := m p) (m' := m' p) (a _) (b p) (h p) (h' p)

variable [X.Scalar K] [A.Stable K] [A'.Stable K]

lemma Semilinear.subquot [Y.Scalar L] [B.Stable L] [B'.Stable L] {σ : K →+* L}
    (hf : f.Semilinear σ) (m : f.MapsTo A B) (m' : f.MapsTo A' B') :
    (f.subquot m m').Semilinear σ :=
  (hf.restrict m).mapQuot (m.comap_ι m')

lemma Linear.subquot [Y.Scalar K] [B.Stable K] [B'.Stable K]
    (hf : f.Linear K) (m : f.MapsTo A B) (m' : f.MapsTo A' B') :
    (f.subquot m m').Linear K :=
  (hf.restrict m).mapQuot (m.comap_ι m')

end Hom

namespace Arrow

variable {T : Site} {V : Site} {Y : CxSh T} {Z : CxSh V}

variable {A A' : X.Subcomplex} {B B' : Y.Subcomplex} {C C' : Z.Subcomplex}
  {f : X.Arrow Y} {g : Y.Arrow Z}

lemma MapsTo.comap_ι (m : f.MapsTo A B) (m' : f.MapsTo A' B') :
    (f.restrict m).MapsTo (A'.comap A.ι) (B'.comap B.ι) :=
  fun p => (m p).comap_ι (m' p)

@[implicit_reducible]
def subquot (f : X.Arrow Y) (m : f.MapsTo A B) (m' : f.MapsTo A' B') :
    (A.subquot A').Arrow (B.subquot B') :=
  (f.restrict m).mapQuot (m.comap_ι m')

lemma subquot_app (m : f.MapsTo A B) (m' : f.MapsTo A' B') (p) :
    (f.subquot m m').app p = (f.app p).subquot (m p) (m' p) := rfl

lemma subquot_id :
    (id X).subquot (mapsTo_id.mpr (le_refl A)) (mapsTo_id.mpr (le_refl A')) = id _ :=
  mapQuot_id

lemma subquot_comp (n : g.MapsTo B C) (n' : g.MapsTo B' C')
    (m : f.MapsTo A B) (m' : f.MapsTo A' B') :
    (g.subquot n n').comp (f.subquot m m') =
      (g.comp f).subquot (n.comp m) (n'.comp m') :=
  mapQuot_comp (n.comap_ι n') (m.comap_ι m')

lemma subquot_πsq (m : f.MapsTo A B) (m' : f.MapsTo A' B') :
    (f.subquot m m').comp (A.πsq A').arrow = (B.πsq B').arrow.comp (f.restrict m) :=
  mapQuot_π _ _

lemma qiso_subquot {m : f.MapsTo A B} {m' : f.MapsTo A' B'}
    (a : A' ≤ A) (b : B' ≤ B)
    (h : (f.restrict m).Qiso) (h' : (f.restrict m').Qiso) :
    (f.subquot m m').Qiso :=
  fun p => Cx.Hom.qiso_subquot (m := m p) (m' := m' p) (a _) (b p) (h p) (h' p)

variable [X.Scalar K] [A.Stable K] [A'.Stable K]

lemma Semilinear.subquot [Y.Scalar L] [B.Stable L] [B'.Stable L] {σ : K →+* L}
    (hf : f.Semilinear σ) (m : f.MapsTo A B) (m' : f.MapsTo A' B') :
    (f.subquot m m').Semilinear σ :=
  (hf.restrict m).mapQuot (m.comap_ι m')

lemma Linear.subquot [Y.Scalar K] [B.Stable K] [B'.Stable K]
    (hf : f.Linear K) (m : f.MapsTo A B) (m' : f.MapsTo A' B') :
    (f.subquot m m').Linear K :=
  (hf.restrict m).mapQuot (m.comap_ι m')

end Arrow

end CxSh

namespace Coeffs

variable {S : Sites J} {X : Coeffs S}

variable {K : Type*} {L : Type*} [Ring K] [Ring L]

namespace Subcomplex

variable (A A' : X.Subcomplex)

/-- `A.subquot A'` is `A/A'` when `A' ≤ A`, and `A/(A'∩A)` in general. -/
abbrev subquot := (A'.comap A.ι).quot

abbrev πsq : A.cx.Hom (A.subquot A') := (A'.comap A.ι).π

lemma linear_πsq [X.Scalar K] [A.Stable K] [A'.Stable K] :
    (A.πsq A').Linear K := linear_π _

lemma subquot_obj (p) : (A.subquot A').obj p = (A p).subquot (A' p) := rfl

lemma πsq_app (p) : (A.πsq A').app p = (A p).πsq (A' p) := rfl

end Subcomplex

namespace Hom

variable {Y : Coeffs S} {Z : Coeffs S}

variable {A A' : X.Subcomplex} {B B' : Y.Subcomplex} {C C' : Z.Subcomplex}
  {f : X.Hom Y} {g : Y.Hom Z}

lemma MapsTo.comap_ι (m : f.MapsTo A B) (m' : f.MapsTo A' B') :
    (f.restrict m).MapsTo (A'.comap A.ι) (B'.comap B.ι) :=
  fun p => (m p).comap_ι (m' p)

@[implicit_reducible]
def subquot (f : X.Hom Y) (m : f.MapsTo A B) (m' : f.MapsTo A' B') :
    (A.subquot A').Hom (B.subquot B') :=
  (f.restrict m).mapQuot (m.comap_ι m')

lemma subquot_app (m : f.MapsTo A B) (m' : f.MapsTo A' B') (p) :
    (f.subquot m m').app p = (f.app p).subquot (m p) (m' p) := rfl

lemma subquot_id :
    (id X).subquot (mapsTo_id.mpr (le_refl A)) (mapsTo_id.mpr (le_refl A')) = id _ :=
  mapQuot_id

lemma subquot_comp (n : g.MapsTo B C) (n' : g.MapsTo B' C')
    (m : f.MapsTo A B) (m' : f.MapsTo A' B') :
    (g.subquot n n').comp (f.subquot m m') =
      (g.comp f).subquot (n.comp m) (n'.comp m') :=
  mapQuot_comp (n.comap_ι n') (m.comap_ι m')

lemma subquot_πsq (m : f.MapsTo A B) (m' : f.MapsTo A' B') :
    (f.subquot m m').comp (A.πsq A') = (B.πsq B').comp (f.restrict m) :=
  mapQuot_π _ _

variable [X.Scalar K] [A.Stable K] [A'.Stable K]

lemma Semilinear.subquot [Y.Scalar L] [B.Stable L] [B'.Stable L] {σ : K →+* L}
    (hf : f.Semilinear σ) (m : f.MapsTo A B) (m' : f.MapsTo A' B') :
    (f.subquot m m').Semilinear σ :=
  (hf.restrict m).mapQuot (m.comap_ι m')

lemma Linear.subquot [Y.Scalar K] [B.Stable K] [B'.Stable K]
    (hf : f.Linear K) (m : f.MapsTo A B) (m' : f.MapsTo A' B') :
    (f.subquot m m').Linear K :=
  (hf.restrict m).mapQuot (m.comap_ι m')

end Hom

namespace Arrow

variable {T : Sites J} {V : Sites J} {Y : Coeffs T} {Z : Coeffs V}

variable {A A' : X.Subcomplex} {B B' : Y.Subcomplex} {C C' : Z.Subcomplex}
  {f : X.Arrow Y} {g : Y.Arrow Z}

lemma MapsTo.comap_ι (m : f.MapsTo A B) (m' : f.MapsTo A' B') :
    (f.restrict m).MapsTo (A'.comap A.ι) (B'.comap B.ι) :=
  fun p => (m p).comap_ι (m' p)

@[implicit_reducible]
def subquot (f : X.Arrow Y) (m : f.MapsTo A B) (m' : f.MapsTo A' B') :
    (A.subquot A').Arrow (B.subquot B') :=
  (f.restrict m).mapQuot (m.comap_ι m')

lemma subquot_app (m : f.MapsTo A B) (m' : f.MapsTo A' B') (p) :
    (f.subquot m m').app p = (f.app p).subquot (m p) (m' p) := rfl

lemma subquot_id :
    (id X).subquot (mapsTo_id.mpr (le_refl A)) (mapsTo_id.mpr (le_refl A')) = id _ :=
  mapQuot_id

lemma subquot_comp (n : g.MapsTo B C) (n' : g.MapsTo B' C')
    (m : f.MapsTo A B) (m' : f.MapsTo A' B') :
    (g.subquot n n').comp (f.subquot m m') =
      (g.comp f).subquot (n.comp m) (n'.comp m') :=
  mapQuot_comp (n.comap_ι n') (m.comap_ι m')

lemma subquot_πsq (m : f.MapsTo A B) (m' : f.MapsTo A' B') :
    (f.subquot m m').comp (A.πsq A').arrow = (B.πsq B').arrow.comp (f.restrict m) :=
  mapQuot_π _ _

variable [X.Scalar K] [A.Stable K] [A'.Stable K]

lemma Semilinear.subquot [Y.Scalar L] [B.Stable L] [B'.Stable L] {σ : K →+* L}
    (hf : f.Semilinear σ) (m : f.MapsTo A B) (m' : f.MapsTo A' B') :
    (f.subquot m m').Semilinear σ :=
  (hf.restrict m).mapQuot (m.comap_ι m')

lemma Linear.subquot [Y.Scalar K] [B.Stable K] [B'.Stable K]
    (hf : f.Linear K) (m : f.MapsTo A B) (m' : f.MapsTo A' B') :
    (f.subquot m m').Linear K :=
  (hf.restrict m).mapQuot (m.comap_ι m')

end Arrow

end Coeffs

end OAI.NumberTheory.Transcendence
