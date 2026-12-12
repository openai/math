module

public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.DetectorFiniteLevel
public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.DetectorPairs
public import OAI.NumberTheory.Transcendence.Geo.Along.Naive

/-!
# Seed cohomology and change of base

`SeedH` uses the unit-diagram cell. We collect its scalar,
base change and global forms API. We relate to the sprig
(its image cell in schemes, isomorphic to `Cell.single`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector

open CategoryTheory AlgebraicGeometry LogSch LogFam Opposite Vertex Geo Cell Module

attribute [local irreducible] DiffSpace.derived DiffSpace.sections DiffSpace.into
  space Map.space spaceScalar

section

variable {K L M : Type} [CommRing K] [CommRing L] [CommRing M]
    {X : SchFT K} {Y : SchFT L} {Z : SchFT M}
    {σ : K →+* L} {τ : L →+* M}

/-- Cartesian square. -/
abbrev Link (σ : K →+* L) (Y : SchFT L) (X : SchFT K) :=
  SFT.Cart (Sp.map σ) Y X

namespace Link
variable (f : Link σ Y X)

def diagram : SFT.CartNat (Sp.map σ) (shape Y) (shape X) where
  app _ := f
  comm _ := (Category.id_comp _).trans (Category.comp_id _).symm

abbrev total : DMap (unitFam Y) (unitFam X) (unitsMap (Sp.map σ)) :=
  f.diagram.units

abbrev vertex : (fam Y).Map (fam X) (unitsMap (Sp.map σ)) :=
  f.total.app ()

def form : (gforms X).Hom (gforms Y) := f.vertex.sec

lemma form_semi : f.form.Semilinear σ :=
  f.vertex.sec_semi σ (unitsMap_mapSec σ)

def sheet (i : ℤ) : Sheet X i →ₛₗ[σ] Sheet Y i :=
  f.form.cycleMap f.form_semi i

lemma sheet_bc (h : σ.Flat) (i : ℤ) : IsBC σ (f.sheet i) := by
  have : CompactSpace X.X := QuasiCompact.compactSpace_of_compactSpace X.π
  have : QuasiSeparatedSpace X.X := quasiSeparatedSpace_of_quasiSeparated X.π
  let : IsIso (𝟙 (Sp K)) := IsIso.id _
  let : IsIso (𝟙 (Sp L)) := IsIso.id _
  have : CompactSpace (fam X).X := inferInstanceAs (CompactSpace X.X)
  have : QuasiSeparatedSpace (fam X).X := inferInstanceAs (QuasiSeparatedSpace X.X)
  have k : f.vertex.IsBC := f.diagram.isBC_units.app ()
  have b : f.form.TermBC σ :=
    k.termBC_sec (t := 𝟙 (Sp K)) (s := 𝟙 (Sp L))
      (IsPullback.of_vert_isIso ⟨(Category.comp_id _).trans (Category.id_comp _).symm⟩)
      h (piece_qc (unitsMap_strict X.π))
  exact b.cycle h i

def edge (i : ℤ) : SeedH X i →ₛₗ[σ] SeedH Y i :=
  (seed.cohNat f.total.dr).HSemilinear
    (cohNat_semilinear (f.total.dr_semi σ (unitsMap_mapSec σ))) i

lemma edge_eq (i : ℤ) (x) : f.edge i x = f.total.hcell seed i x := rfl

lemma edge_bc [CohFacts] (h : σ.Flat) (i : ℤ) : IsBC σ (f.edge i) := by
  have e : (seed.cohNat f.total.dr).HBC σ :=
    CohFacts.hbc σ (T := units (Sp K)) (S := units (Sp L)) (𝟙 _) (𝟙 _) (f := f.total) seed
      (fun _ => admissible_ofSFT _ X) (fun _ => inferInstanceAs (IsSFT X.π))
      f.diagram.isBC_units ((Category.comp_id _).trans (Category.id_comp _).symm)
      (Or.inl h)
  exact e.isBC i

lemma sheet_comp (g : Link τ Z Y) {ν : K →+* M}
    (k : Link ν Z X) (h : g.hom ≫ f.hom = k.hom) (i : ℤ) (x) :
    g.sheet i (f.sheet i x) = k.sheet i x :=
  Subtype.ext (congrArg (fun m => m.f i x.val)
    ((Map.sec_comp f.vertex g.vertex).symm.trans (Map.sec_congr (g := k.vertex) (toUnits_ext h))))

lemma insert_sq :
    (seed.cohNat f.total.dr).comp (insertSeed X) =
      (insertSeed Y).comp f.form := by
  refine Cx.Hom.ext fun i x => coh_ext' _ fun a j h => ?_
  cases a
  change (0:ℤ) + j = i at h
  rw [zero_add] at h
  subst j
  rw [Cx.Hom.comp_f, AddMonoidHom.comp_apply, val_cohNat, Cx.Hom.comp_f,
    AddMonoidHom.comp_apply, val_insertSeed, val_insertSeed]
  exact congrArg (fun m => m.f i x) f.vertex.dr_secInto

end Link

lemma insertSeed_linear (X : SchFT K) : (insertSeed X).Linear K :=
  (Cx.linear_iso_inv (shed X) (cohSingleIso_linear (DR (unitFam X)) K ())).comp
    (Ninto_linear (op X))

/-- Put a closed form into seed cohomology. -/
def put (X : SchFT K) (i : ℤ) : Sheet X i →ₗ[K] SeedH X i :=
  (insertSeed X).HLinear (insertSeed_linear X) i ∘ₗ (gforms X).clLinear K i

lemma put_eq (X : SchFT K) (i : ℤ) (x) :
    put X i x = (insertSeed X).H i ((gforms X).cl x.val) := rfl

lemma Link.edge_put (f : Link σ Y X) (i : ℤ) (x) :
    f.edge i (put X i x) = put Y i (f.sheet i x) := by
  refine (Cx.Hom.H_square f.insert_sq i ((gforms X).cl x.val)).trans ?_
  rw [Cx.Hom.H_cl f.form x.property]
  rfl

abbrev sprig (X : SchFT K) := seed.map (shape X)

def trimIso (X : SchFT K) : sprig X ≅ Cell.single X := mapSingleIso (shape X) ()

def sprout (X : SchFT K) (i : ℤ) : SeedH X i ≃ₗ[K] (sprig X).HN i :=
  (seed.mapN (shape X) i).symm

def Link.path (f : Link σ Y X) : Along (sprig Y) (sprig X) (Sp.map σ) :=
  seed.cartAlong f.diagram

lemma Link.cart_path (f : Link σ Y X) : f.path.IsCart :=
  seed.isCart_cartAlong _

lemma Link.path_sprout (f : Link σ Y X) (i : ℤ) (x) :
    f.path.pullN i (sprout X i x) = sprout Y i (f.edge i x) := by
  rw [path, sprout, sprout, LinearEquiv.eq_symm_apply]
  rw [mapN_pull, LinearEquiv.apply_symm_apply]
  rfl

lemma shed_trim (X : SchFT K) :
    (cohSingleIso (N K) X).hom.comp
        ((Cell.pull (N K) (trimIso X).inv).comp (seed.cohMapIso (shape X) (N K)).inv) =
      (shed X).hom := by
  refine Cx.Hom.ext fun i x => ?_
  simp [val_pull, trimIso, shed]

lemma shed_put (X : SchFT K) (i : ℤ) (x) :
    (shed X).hom.H i (put X i x) =
      ((Ninto K).app (op X)).H i ((gforms X).cl x.val) := by
  rw [put_eq, insertSeed, Cx.Hom.comp_H]
  exact (Cx.isoH (shed X) i).apply_symm_apply _

lemma triple {A B C D : Cx.{0}} {f : A.Hom B} {g : B.Hom C} {h : C.Hom D} {m : A.Hom D}
    (e : h.comp (g.comp f) = m) (i : ℤ) (x) :
    h.H i (g.H i (f.H i x)) = m.H i x := by
  rw [← e, Cx.Hom.comp_H, Cx.Hom.comp_H]
  rfl

lemma trim_sprout (X : SchFT K) (i : ℤ) (x) :
    (cohSingleIso (N K) X).hom.H i (Cell.pullN i (trimIso X).inv (sprout X i x)) =
      (shed X).hom.H i x :=
  triple (shed_trim X) i x

def Link.toSingle (f : Link σ Y X) : Along (sprig Y) (Cell.single X) (Sp.map σ) :=
  f.path.rcomp (trimIso X).hom

lemma Link.cart_toSingle (f : Link σ Y X) : f.toSingle.IsCart :=
  f.cart_path.rcomp _

end

variable {K L : Type} [Field K] [Field L] {X : SchFT K} {Y : SchFT L}
    {σ : K →+* L}

/-- Seed to sprig de Rham. -/
def bloom (X : SchFT K) (i : ℤ) : SeedH X i →ₗ[K] (sprig X).HD i :=
  (sprig X).fromN i ∘ₗ (sprout X i).toLinearMap

lemma bloom_put (X : SchFT K) (i : ℤ) (x) :
    bloom X i (put X i x) = Cell.pullD i (trimIso X).hom (sheetClass X i x) := by
  refine (Cell.pullDIso i (trimIso X)).symm_apply_eq.mp ?_
  apply (singleD i X).injective
  change _ = singleD i X (sheetClass X i x)
  change singleD i X (Cell.pullD i (trimIso X).inv
    ((sprig X).fromN i (sprout X i (put X i x)))) = _
  rw [sheetClass_apply, LinearEquiv.apply_symm_apply, pullD_fromN, singleD_fromN]
  change _ = (((dRunit K).app (op X)).comp ((Ninto K).app _)).H i _
  rw [Cx.Hom.comp_H, AddMonoidHom.comp_apply]
  exact congrArg _ ((trim_sprout X i _).trans (shed_put X i x))

lemma Link.path_bloom (f : Link σ Y X) (i : ℤ) (x) :
    f.path.pullD i (bloom X i x) = bloom Y i (f.edge i x) :=
  (f.path.pullD_fromN _).trans
    (congrArg ((sprig Y).fromN i) (f.path_sprout i x))

lemma Link.toSingle_sheetClass (f : Link σ Y X) (i : ℤ) (x) :
    f.toSingle.pullD i (sheetClass X i x) = bloom Y i (put Y i (f.sheet i x)) := by
  rw [toSingle, Along.pullD_rcomp, ← bloom_put, path_bloom, edge_put]

end OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector
