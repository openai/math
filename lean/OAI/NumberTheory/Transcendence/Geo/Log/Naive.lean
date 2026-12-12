module

public import OAI.NumberTheory.Transcendence.Geo.Log.DR
public import OAI.NumberTheory.Transcendence.Deep.Frob.Units
public import OAI.NumberTheory.Transcendence.Geo.QC.Scalar
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.CohNat

/-!
# Naïve de Rham cochains

For a (small) base ring:

* `Geo.N`: derived global sections of the relative de Rham complex.
* `Geo.NΓ`: global sections.
* `Geo.Ninto`, `Geo.Nbase`.

Also `Geo.naive F` for any theory `F`, to accommodate variants.
Performance: see header of `Log.DR`, consider

    open OAI.NumberTheory.Transcendence
    attribute [local irreducible]
      DiffSpace.derived DiffSpace.sections DiffSpace.into
      LogFam.space LogFam.Map.space LogFam.spaceScalar

-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

variable {K L M : Type} [CommRing K] [CommRing L] [CommRing M]

namespace LogSch

/-- Global sections from the base ring on a spectrum. -/
abbrev spScalars (K : Type) [CommRing K] := Scheme.Hom.spSections (𝟙 (Sp K))

lemma Hom.mapSec_spScalars {S T : LogSch} (u : S ⟶ T) {f : T.X ⟶ Sp K} {g : S.X ⟶ Sp L}
    (σ : K →+* L) (h : u.hom ≫ f = g ≫ Sp.map σ) (x : K) :
    u.mapSec (f.spSections x) = g.spSections (σ x) :=
  DFunLike.congr_fun (Scheme.Hom.liesOver_spSections h) x

lemma unitsMap_mapSec (σ : K →+* L) (x : K) :
    (unitsMap (Sp.map σ)).mapSec (spScalars K x) = spScalars L (σ x) :=
  Hom.mapSec_spScalars _ _ ((Category.comp_id _).trans (Category.id_comp _).symm) _

end LogSch

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar

attribute [local implicit_reducible] SFT.baseChangeFunctor
attribute [local instance] Cx.ScalarF.comp'

namespace Geo

open LogFam LogSch

variable (K) in
@[implicit_reducible]
def naiveSpaces : SchFT K ⥤ DiffSpace := spaces (ofSFT (Sp K))

variable (K) in
def naiveScalars : DiffSpace.Scalars (naiveSpaces K) K :=
  spaceScalars _ (spScalars K)

def naiveCart (σ : K →+* L) :
    DMap (SFT.baseChangeFunctor (Sp.map σ) ⋙ ofSFT (Sp L)) (ofSFT (Sp K))
      (unitsMap (Sp.map σ)) :=
  (SFT.cartNat (𝟭 (SchFT K)) (Sp.map σ)).units

lemma naiveCart_isBC (σ : K →+* L) : (naiveCart σ).IsBC :=
  (SFT.cartNat (𝟭 (SchFT K)) (Sp.map σ)).isBC_units

def naiveSpacesBase (σ : K →+* L) :
    (SFT.baseChangeFunctor (Sp.map σ) ⋙ naiveSpaces L) ⟶ naiveSpaces K :=
  (naiveCart σ).spacesMap

lemma naiveScalars_maps (σ : K →+* L) :
    (naiveScalars K).Maps
      ((naiveScalars L).reindex (SFT.baseChangeFunctor (Sp.map σ))) σ
      (naiveSpacesBase σ) :=
  (naiveCart σ).spaceScalars_maps _ (unitsMap_mapSec σ)

/-- Canonical identification after base-changing along the identity ring map. -/
abbrev naiveRingIdIso (X : SchFT K) :
    X.baseChange (Sp.map (RingHom.id K)) ≅ X :=
  (X.cart _).iso ((SFT.Cart.id X).cast Sp.map_id.symm)

lemma naiveSpacesBase_id (X : SchFT K) :
    (naiveSpacesBase (RingHom.id K)).app X = (naiveSpaces K).map (naiveRingIdIso X).hom := by
  apply Map.space_congr
  apply toUnits_ext
  simpa using! ((X.cart _).iso_hom ((SFT.Cart.id X).cast Sp.map_id.symm)).symm

lemma naiveSpacesBase_comp (σ : K →+* L) (τ : L →+* M) (X : SchFT K) :
    (naiveSpacesBase τ).app (X.baseChange (Sp.map σ)) ≫ (naiveSpacesBase σ).app X =
      (naiveSpaces M).map (X.baseChangeCompIso _ _ _ (Sp.map_comp τ σ).symm).hom ≫
        (naiveSpacesBase (τ.comp σ)).app X := by
  let g := (X.baseChangeCompIso _ _ _ (Sp.map_comp τ σ).symm).hom
  refine (Map.space_comp ((naiveCart τ).app (X.baseChange (Sp.map σ)))
    ((naiveCart σ).app X)).symm.trans ?_
  refine Eq.trans ?_ (Map.space_comp ((ofSFT (Sp M)).map g)
    ((naiveCart (τ.comp σ)).app X))
  exact Map.space_congr (toUnits_ext
    (SFT.baseChangeCompIso_hom (G := X) _ _ _ (Sp.map_comp τ σ).symm).symm)

/-! ### Applying theories -/

section
variable (F : DiffSpace.Theory)

/-- The naïve presheaf given a theory. -/
@[implicit_reducible]
def naive (F : DiffSpace.Theory) (K : Type) [CommRing K] : (SchFT K)ᵒᵖ ⥤ Cx :=
  F.eval (naiveSpaces K)

instance : Cx.ScalarF K (naive F K) :=
  F.scalars (naiveScalars K)

def naiveBase (σ : K →+* L) :
    Cx.NatX (naive F K) ((SFT.baseChangeFunctor (Sp.map σ)).op ⋙ naive F L) :=
  F.nat (naiveSpacesBase σ)

lemma naiveBase_semi (σ : K →+* L) : (naiveBase F σ).Semilinear σ :=
  F.semi_nat (naiveScalars_maps σ)

lemma naiveBase_id (X : SchFT K) :
    (naiveBase F (RingHom.id K)).app (op X) =
      (naive F K).map (naiveRingIdIso X).hom.op :=
  congrArg F.map (naiveSpacesBase_id X)

lemma naiveBase_comp (σ : K →+* L) (τ : L →+* M) (X : SchFT K) :
    ((naiveBase F τ).app (op (X.baseChange (Sp.map σ)))).comp ((naiveBase F σ).app (op X)) =
      ((naive F M).map (X.baseChangeCompIso _ _ _ (Sp.map_comp τ σ).symm).hom.op).comp
        ((naiveBase F (τ.comp σ)).app (op X)) :=
  (F.map_comp _ _).symm.trans
    ((congrArg F.map (naiveSpacesBase_comp σ τ X)).trans (F.map_comp _ _))

end

section

variable {F G : DiffSpace.Theory} (u : DiffSpace.TheoryMap F G)

def naiveMap (u : DiffSpace.TheoryMap F G) (K : Type) [CommRing K] :
    Cx.NatX (naive F K) (naive G K) :=
  u.eval (naiveSpaces K)

lemma naiveMap_linear : (naiveMap u K).Linear K :=
  u.eval_linear (naiveScalars K)

lemma naiveMap_base (σ : K →+* L) :
    (naiveBase G σ).comp (naiveMap u K) =
      ((naiveMap u L).whisker (SFT.baseChangeFunctor (Sp.map σ)).op).comp (naiveBase F σ) :=
  u.eval_nat (naiveSpacesBase σ)

end

/-! ### The de Rham presheaves -/

/-- Naïve de Rham cochains (hypercohomology). -/
abbrev N (K : Type) [CommRing K] := naive DiffSpace.derived K

/-- Global forms. -/
abbrev NΓ (K : Type) [CommRing K] := naive DiffSpace.sections K

abbrev Nbase (σ : K →+* L) := naiveBase DiffSpace.derived σ

abbrev NΓbase (σ : K →+* L) := naiveBase DiffSpace.sections σ

abbrev Ninto (K : Type) [CommRing K] : Cx.NatX (NΓ K) (N K) := naiveMap DiffSpace.into K

lemma Nbase_semi (σ : K →+* L) : (Nbase σ).Semilinear σ := naiveBase_semi _ _

lemma Ninto_linear : (Ninto K).Linear K := naiveMap_linear _

lemma Ninto_base (σ : K →+* L) :
    (Nbase σ).comp (Ninto K) =
      ((Ninto L).whisker (SFT.baseChangeFunctor (Sp.map σ)).op).comp (NΓbase σ) :=
  naiveMap_base _ σ

lemma N_eq (K : Type) [CommRing K] :
    N K = DR (ofSFT (Sp K)) := rfl

lemma N_scalar (K : Type) [CommRing K] :
    (inferInstance : Cx.ScalarF K (N K)) = drScalar (ofSFT (Sp K)) (spScalars K) := rfl

lemma Nbase_eq (σ : K →+* L) : Nbase σ = (naiveCart σ).dr := rfl

variable {J : Type*} [Category* J]

lemma N_whisker (X : J ⥤ SchFT K) :
    X.op ⋙ N K = DR (X ⋙ ofSFT (Sp K)) := rfl

lemma N_whisker_scalar (X : J ⥤ SchFT K) :
    (inferInstance : Cx.ScalarF K (X.op ⋙ N K)) =
      drScalar (X ⋙ ofSFT (Sp K)) (spScalars K) := rfl

lemma Nbase_whisker (σ : K →+* L) (X : J ⥤ SchFT K) :
    (Nbase σ).whisker X.op = (SFT.cartNat X (Sp.map σ)).units.dr := rfl

end Geo
end OAI.NumberTheory.Transcendence
