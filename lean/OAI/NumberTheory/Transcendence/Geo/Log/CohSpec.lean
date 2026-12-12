module

public import OAI.NumberTheory.Transcendence.Geo.Log.Naive
public import OAI.NumberTheory.Transcendence.Geo.QC.Defs
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
public import OAI.NumberTheory.Transcendence.Geo.Cx.BCSum
public import OAI.NumberTheory.Transcendence.Geo.Cx.Trunc
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Finiteness and base change for relative log de Rham cohomology: spec

`LogFam.CohFacts` assembly node.
For a single family `A`, `A.drCx` denotes what `DR` returns on it.
For cells the results are stated on `(c.coh (DR ...)).H`, i.e.
`LogFam.hcell` (defined elsewhere).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.LogFam

open AlgebraicGeometry CategoryTheory

attribute [local irreducible] DiffSpace.derived space Map.space spaceScalar

variable {S T U : LogSch}
variable {A : LogFam S} {B : LogFam T} {C : LogFam U}
variable {u : S ⟶ T} {v : T ⟶ U}
variable {R K L : Type} [CommRing R] [CommRing K] [CommRing L]

abbrev drCx (A : LogFam S) := DiffSpace.derived.obj A.space

abbrev drAction (A : LogFam S) (α : K →+* S.X.𝒪.Sections) : A.drCx.Scalar K :=
  DiffSpace.derived.scalar (A.spaceScalar α)

def Map.dr (f : A.Map B u) : B.drCx ⟶ₖ A.drCx :=
  DiffSpace.derived.map f.space

lemma Map.dr_id (A : LogFam S) : Map.dr (𝟙 A) = .id _ := by
  rw [Map.dr, Map.space_id, DiffSpace.Theory.map_id]

lemma Map.dr_comp (f : A.Map B u) (g : B.Map C v) :
    (g.comp f).dr = f.dr.comp g.dr := by
  rw [Map.dr, Map.space_comp, DiffSpace.Theory.map_comp]
  rfl

lemma Map.dr_congr {u' : S ⟶ T} {f : A.Map B u} {g : A.Map B u'}
    (e : f.hom = g.hom) :
    f.dr = g.dr := congrArg DiffSpace.derived.map (Map.space_congr e)

lemma Map.dr_semi (f : A.Map B u) (σ : K →+* L)
    {α : K →+* T.X.𝒪.Sections} {β : L →+* S.X.𝒪.Sections}
    (e : ∀ k, u.mapSec (α k) = β (σ k)) :
    letI := B.drAction α
    letI := A.drAction β
    f.dr.Semilinear σ := DiffSpace.derived.semi (f.spaceScalar_maps σ e)

lemma DMap.dr_app {J : Type*} [Category* J] {X : J ⥤ LogFam S} {Y : J ⥤ LogFam T}
    (f : DMap X Y u) (j : Jᵒᵖ) : f.dr.app j = (f.app j.unop).dr := rfl

/-- Relative forms satisfy our finiteness hypothesis,
either by strictness (ordinary forms), or vector bundle 1-forms. -/
def Admissible (A : LogFam S) : Prop :=
  A.π.IsStrict ∨ A.diff.omega.VB

/-- For base change along non-flat maps, our extra geometric hypotheses. -/
def FlatFamily (A : LogFam S) : Prop :=
  Flat A.π.hom ∧ A.diff.omega.VB

lemma FlatFamily.admissible (h : A.FlatFamily) : A.Admissible := Or.inr h.2

lemma admissible_ofSFT (S : Scheme.{0}) (X : SFT S) :
    ((ofSFT S).obj X).Admissible :=
  Or.inl (LogSch.unitsMap_strict _)

class CohFacts : Prop where
  /-- Projective finiteness. -/
  vertex_finite {K : Type} [CommRing K] [IsNoetherianRing K]
    {S : LogSch} (s : S.X ⟶ Sp K) [IsIso s] {A : LogFam S} (proj : IsProjective A.π.hom)
    (adm : A.Admissible) :
    letI := A.drAction s.spSections
    A.drCx.HBoundedBelow ∧ A.drCx.HBoundedAbove ∧ ∀ i, Module.Finite K (A.drCx.H i)
  finite {K : Type} [CommRing K] [IsNoetherianRing K]
    {S : LogSch} (s : S.X ⟶ Sp K) [IsIso s]
    {J : Type} [SmallCategory J] {X : J ⥤ LogFam S} (c : Cell J)
    (proj : ∀ j, IsProjective (X.obj j).π.hom) (adm : ∀ j, (X.obj j).Admissible) :
    letI := drScalar X s.spSections
    (c.coh (DR X)).HBoundedBelow ∧ (c.coh (DR X)).HBoundedAbove ∧
      ∀ i, Module.Finite K ((c.coh (DR X)).H i)
  /-- Base change if either the base extension is flat,
  or the families, forms, and source cohomologies are. -/
  vertex_hbc {K L : Type} [CommRing K] [CommRing L] (σ : K →+* L)
    {S T : LogSch} (t : T.X ⟶ Sp K) [IsIso t] (s : S.X ⟶ Sp L) [IsIso s]
    {u : S ⟶ T} {A : LogFam S} {B : LogFam T} {f : A.Map B u}
    (adm : B.Admissible) (ft : IsSFT B.π.hom) (bc : f.IsBC)
    (square : u.hom ≫ t = s ≫ Sp.map σ) :
    letI := B.drAction t.spSections
    letI := A.drAction s.spSections
    (σ.Flat ∨ (B.FlatFamily ∧ ∀ i, Module.Flat K (B.drCx.H i))) →
      f.dr.HBC σ
  hbc {K L : Type} [CommRing K] [CommRing L] (σ : K →+* L)
    {S T : LogSch} (t : T.X ⟶ Sp K) [IsIso t] (s : S.X ⟶ Sp L) [IsIso s]
    {J : Type} [SmallCategory J] {X : J ⥤ LogFam T} {Y : J ⥤ LogFam S}
    {u : S ⟶ T} {f : DMap Y X u} (c : Cell J)
    (adm : ∀ j, (X.obj j).Admissible) (ft : ∀ j, IsSFT (X.obj j).π.hom)
    (bc : f.IsBC) (square : u.hom ≫ t = s ≫ Sp.map σ) :
    letI := drScalar X t.spSections
    letI := drScalar Y s.spSections
    (σ.Flat ∨ ((∀ j, (X.obj j).FlatFamily) ∧
      ∀ i, Module.Flat K ((c.coh (DR X)).H i))) →
        (c.cohNat f.dr).HBC σ

/-! ## Consequences -/

variable [CohFacts]

open Geo

attribute [local implicit_reducible] SFT.baseChangeFunctor
attribute [local instance] Cx.ScalarF.comp'

lemma _root_.OAI.NumberTheory.Transcendence.Geo.Nbase_hbc {σ : K →+* L} (h : σ.Flat) :
    (Nbase σ).HBC σ := by
  let := IsIso.id (Sp K)
  let := IsIso.id (Sp L)
  intro X
  exact CohFacts.vertex_hbc σ (T := .units (Sp K))
    (S := .units (Sp L)) (𝟙 (Sp K)) (𝟙 (Sp L))
    (admissible_ofSFT _ X.unop) (inferInstanceAs (IsSFT X.unop.π))
    ((naiveCart_isBC σ).app X.unop)
    ((Category.comp_id _).trans (Category.id_comp _).symm) (Or.inl h)

lemma _root_.OAI.NumberTheory.Transcendence.Geo.N_finite [IsNoetherianRing K]
    (X : SchFT K) (proj : IsProjective X.π) (i : ℤ) :
    Module.Finite K (((N K).obj (.op X)).H i) := by
  let := IsIso.id (Sp K)
  exact (CohFacts.vertex_finite (S := .units (Sp K)) (𝟙 (Sp K))
    (A := (ofSFT _).obj X) proj (admissible_ofSFT _ X)).2.2 i

end OAI.NumberTheory.Transcendence.LogFam
