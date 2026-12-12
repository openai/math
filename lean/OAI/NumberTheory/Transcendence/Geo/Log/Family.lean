module

public import OAI.NumberTheory.Transcendence.Geo.Log.Diagram
public import OAI.NumberTheory.Transcendence.Deep.TraySh.PLDiagramGeom

/-!
# Relative de Rham complex on families

For a family `A : LogFam S`, `A.diff` gives the relative logarithmic
de Rham complex. We package mainly for diagrams `X : J ⥤ LogFam S`:

* `diffs X`; `forms X : CDGACoeffs (sites X)`, `coeffs X : Coeffs (sites X)`.
* `DMap.formsMap` and `DMap.coeffArrow` over any change of base.
* `constMap X α`: scalar constants given ring map `α : R →+* S.X.𝒪.Sections`.

Reindexing is definitional, though unification across reindexing of the
larger expressions here can cost tens of thousands of heartbeats; we
include lemmas below that may be used instead. Schemes small,
no other hypotheses.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry

variable {S T U : LogSch}

namespace LogSch

abbrev Hom.mapSec (u : S ⟶ T) : T.X.𝒪.Sections →+* S.X.𝒪.Sections :=
  u.hom.map𝒪.sections

lemma comp_mapSec (u : S ⟶ T) (v : T ⟶ U) :
    (u ≫ v).mapSec = u.mapSec.comp v.mapSec :=
  congrArg (fun a => a.toMap.ring.sections) (comp_pl u v)

lemma id_mapSec (S : LogSch) : (𝟙 S : S ⟶ S).mapSec = RingHom.id _ :=
  congrArg (fun a => a.toMap.ring.sections) (id_pl S)

end LogSch

namespace LogFam

variable {A : LogFam S} {B : LogFam T}
variable {u : S ⟶ T} {v : T ⟶ U}

abbrev diff (A : LogFam S) : DiffSh A.total.log := .rel A.π.log

lemma Map.allows (f : A.Map B u) : B.diff.Allows A.diff f.hom.log :=
  DiffSh.allows_rel_square (φ := B.π.pl) (φ' := A.π.pl)
    (u := u.pl) (v := f.hom.pl) (by rw [← LogSch.comp_pl, f.w, LogSch.comp_pl])

lemma Map.mapSec (f : A.Map B u) (x) :
    f.hom.mapSec (B.π.mapSec x) = A.π.mapSec (u.mapSec x) := by
  rw [← RingHom.comp_apply, ← LogSch.comp_mapSec, f.w, LogSch.comp_mapSec, RingHom.comp_apply]

variable {J I : Type*} [Category* J] [Category* I]
variable {X : J ⥤ LogFam S} {Y : J ⥤ LogFam T} {Z : J ⥤ LogFam U}

abbrev diffs (X : J ⥤ LogFam S) : DiffCoeffs (pls X) where
  obj i := (X.obj i).diff
  move f := Map.allows (X.map f)

abbrev forms (X : J ⥤ LogFam S) : CDGACoeffs (sites X) :=
  (diffs X).cdga

abbrev coeffs (X : J ⥤ LogFam S) : Coeffs (sites X) :=
  (forms X).cx

lemma coeffs_reindex (X : J ⥤ LogFam S) (G : I ⥤ J) :
    coeffs (G ⋙ X) = (coeffs X).pre G := rfl

namespace DMap

lemma allows (η : DMap X Y u) : (diffs Y).Allows (diffs X) η.plsMap :=
  fun i => (η.app i).allows

@[implicit_reducible]
def formsMap (η : DMap X Y u) : CDGACoeffs.Map η.sitesMap (forms Y) (forms X) :=
  η.allows.map

lemma formsMap_app (η : DMap X Y u) (i) :
    η.formsMap.app i = (η.app i).allows.map := rfl

@[simp] lemma formsMap_id :
    (ofHom (𝟙 X)).formsMap.arrow = .id _ :=
  (ofHom (𝟙 X)).allows.id_congr plsMap_id

lemma formsMap_comp (η : DMap X Y u) (ε : DMap Y Z v) :
    (ε.comp η).formsMap.arrow = η.formsMap.arrow.comp ε.formsMap.arrow :=
  (η.allows.comp_congr ε.allows _ (plsMap_comp ..).symm).symm

lemma formsMap_congr (η : DMap X Y u)
    {u' : S ⟶ T} (η' : DMap X Y u') (e : ∀ i, (η.app i).hom = (η'.app i).hom) :
    η.formsMap.arrow = η'.formsMap.arrow :=
  η.allows.map_congr _ (PLRingCoeffs.Arrow.ext
    (funext fun i => congrArg (fun a => a.pl.arrow) (e i)))

@[implicit_reducible]
def coeffArrow (η : DMap X Y u) : (coeffs Y).Arrow (coeffs X) :=
  η.formsMap.arrow.cx

lemma coeffArrow_base (η : DMap X Y u) : η.coeffArrow.base = η.sitesMap := rfl

@[simp] lemma coeffArrow_id :
    (ofHom (𝟙 X)).coeffArrow = .id _ := by
  rw [coeffArrow, formsMap_id]; rfl

lemma coeffArrow_comp (η : DMap X Y u) (ε : DMap Y Z v) :
    (ε.comp η).coeffArrow = η.coeffArrow.comp ε.coeffArrow := by
  rw [coeffArrow, formsMap_comp]; rfl

lemma coeffArrow_congr (η : DMap X Y u)
    {u' : S ⟶ T} (η' : DMap X Y u') (e : ∀ i, (η.app i).hom = (η'.app i).hom) :
    η.coeffArrow = η'.coeffArrow :=
  congrArg CDGACoeffs.Arrow.cx (formsMap_congr η η' e)

@[simp] lemma coeffArrow_castBase (η : DMap X Y u) {u' : S ⟶ T} (e : u = u') :
    (η.castBase e).coeffArrow = η.coeffArrow := rfl

lemma coeffArrow_whisker (η : DMap X Y u) (G : I ⥤ J) :
    (η.whisker G).coeffArrow = η.coeffArrow.pre G := rfl

lemma coeffArrow_whiskerRight {G H : I ⥤ J} (θ : G ⟶ H) :
    (ofHom (Functor.whiskerRight θ X)).coeffArrow = (coeffs X).preMap θ := rfl

end DMap

variable {R R' : Type*} [CommRing R] [CommRing R']

abbrev scalarSection (A : LogFam S) (α : R →+* S.X.𝒪.Sections) : R →+* A.X.𝒪.Sections :=
  A.π.mapSec.comp α

lemma diffs_over (X : J ⥤ LogFam S) (α : R →+* S.X.𝒪.Sections) :
    (diffs X).Over (fun i => (X.obj i).scalarSection α) where
  obj _ := DiffSh.rel_over _ α
  move f r := by
    have e := Map.mapSec (X.map f) (α r)
    rw [LogSch.id_mapSec] at e
    exact e

@[implicit_reducible]
def constMap (X : J ⥤ LogFam S) (α : R →+* S.X.𝒪.Sections) : (forms X).ConstMap R :=
  (diffs_over X α).constMap

lemma constMap_reindex (X : J ⥤ LogFam S) (α : R →+* S.X.𝒪.Sections) (G : I ⥤ J) :
    constMap (G ⋙ X) α = (constMap X α).reindex G := rfl

namespace DMap

variable {α : R →+* T.X.𝒪.Sections} {β : R' →+* S.X.𝒪.Sections}

lemma maps (η : DMap X Y u) (g : R →+* R') (h : ∀ r, u.mapSec (α r) = β (g r)) :
    (constMap Y α).Maps (constMap X β) g η.formsMap.arrow :=
  η.allows.maps (diffs_over Y α) (diffs_over X β) g
    (fun i r => ((η.app i).mapSec (α r)).trans (congrArg _ (h r)))

lemma semilinear (η : DMap X Y u) (g : R →+* R') (h : ∀ r, u.mapSec (α r) = β (g r)) :
    letI : (coeffs Y).Scalar R := (constMap Y α).scalar
    letI : (coeffs X).Scalar R' := (constMap X β).scalar
    η.coeffArrow.Semilinear g :=
  (η.maps g h).semilinear

end DMap
end LogFam

end OAI.NumberTheory.Transcendence
