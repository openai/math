module

public import OAI.NumberTheory.Transcendence.Geo.Log.Naive
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Extend
public import OAI.NumberTheory.Transcendence.Geo.Along.Pull

/-!
# Algebraic de Rham, including for singular schemes

For a field K, `dR K` is our complex computing algebraic de Rham cohomology
of separated schemes of finite type over K (intended for characteristic zero).
It is defined by extension (`extend`) of naive de Rham cohomology. That is,
one takes the naive de Rham complex (`N`) on the smooth basis consisting of
pairs, then passes to valuation sheafification and derived sections. Later:
recovers naive de Rham on smooth schemes; satisfies MV/descent; agrees with
Betti; can be computed using resolutions. Here we just record definitions
and functoriality including extension of the ground field.

`A.HD i` is the cohomology for a cell; operations `Cell.pullD i f` etc.

For performance `dR`, `dRScalar`, `dRunit`, `dRbase` are marked irreducible.
When defeq to `extend` is needed, can locally use:

    open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Geo
    attribute [local semireducible] dR dRScalar dRunit dRbase
    attribute [local implicit_reducible] dR dRScalar
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar
attribute [local implicit_reducible] SFT.baseChangeFunctor
attribute [local instance] Cx.ScalarF.comp'

variable {K L M : Type} [Field K] [Field L] [Field M]

namespace Geo
open Deligne

section

attribute [local implicit_reducible] SnPair.openF SnPair.baseChangeFunctor
attribute [local irreducible] extend

variable (K) in
/-- Algebraic de Rham cochains on finite-type separated schemes. -/
def dR : (SchFT K)ᵒᵖ ⥤ Cx.{1} :=
  extend (restrictBasis (N K))

attribute [local implicit_reducible] dR

variable (K) in
@[implicit_reducible]
def dRScalar : Cx.ScalarF K (dR K) :=
  inferInstanceAs (Cx.ScalarF K (extend (restrictBasis (N K))))

instance : Cx.ScalarF K (dR K) := dRScalar K

variable (K) in
/-- The canonical map from naive de Rham cochains. -/
def dRunit : Cx.NatX (N K) (dR K) :=
  fullUnit (N K)

lemma dRunit_linear : (dRunit K).Linear K :=
  fullUnit_linear (N K)

/-- Cochain base change. -/
def dRbase (σ : K →+* L) :
    Cx.NatX (dR K) ((SFT.baseChangeFunctor (Sp.map σ)).op ⋙ dR L) :=
  extendOver σ (restrictOver (Nbase σ))

lemma dRbase_semi (σ : K →+* L) : (dRbase σ).Semilinear σ :=
  extendOver_semilinear (a := restrictOver (Nbase σ)) fun _ => Nbase_semi σ _

lemma dRunit_base (σ : K →+* L) :
    (dRbase σ).comp (dRunit K) =
      ((dRunit L).whisker _).comp (Nbase σ) :=
  extendOver_fullUnit (Nbase σ)

lemma dRbase_id (X : SchFT K) :
    (dRbase (RingHom.id K)).app (op X) =
      (dR K).map (ringIdIso X).hom.op :=
  extendOver_id (restrictOver (Nbase _)) (fun W => naiveBase_id _ W.U) X

lemma dRbase_comp (σ : K →+* L) (τ : L →+* M) (X : SchFT K) :
    ((dRbase τ).app (op (X.baseChange (Sp.map σ)))).comp ((dRbase σ).app (op X)) =
      ((dR M).map (X.baseChangeCompIso _ _ _ (Sp.map_comp τ σ).symm).hom.op).comp
        ((dRbase (τ.comp σ)).app (op X)) :=
  extendOver_comp (restrictOver (Nbase σ)) (restrictOver (Nbase τ))
    (restrictOver (Nbase _)) (fun W => naiveBase_comp _ σ τ W.U) X

end

attribute [irreducible] dR dRScalar dRunit dRbase

variable (K) in
/-- Global forms to algebraic de Rham cochains. -/
def dRforms : Cx.NatX (NΓ K) (dR K) :=
  (dRunit K).comp (Ninto K)

lemma dRforms_linear : (dRforms K).Linear K :=
  fun X => (dRunit_linear X).comp (Ninto_linear X)

lemma dRforms_base (σ : K →+* L) :
    (dRbase σ).comp (dRforms K) =
      ((dRforms L).whisker _).comp (NΓbase σ) := by
  rw [dRforms, ← Cx.NatX.comp_assoc, dRunit_base, Cx.NatX.comp_assoc, Ninto_base]
  rfl

end Geo

namespace Cell
open Geo

variable {X Y Z : Cell (SchFT K)} {i j s : ℤ}

/-- Algebraic de Rham cochains of a cell. -/
abbrev CD (A : Cell (SchFT K)) : Cx.{1} :=
  A.coh (dR K)

/-- Algebraic de Rham cohomology of a cell. -/
abbrev HD (A : Cell (SchFT K)) (i : ℤ) : AddCommGrpCat.{1} :=
  A.CD.H i

/-! ## Operations (parallel to Lefschetz/HS and HSOps) -/

section
variable (i)

/-- Pullback in algebraic de Rham cohomology for a cell morphism. -/
def pullD (f : X ⟶ Y) : Y.HD i →ₗ[K] X.HD i :=
  (pull _ f).HLinear (pull_linear _ _ f) i

lemma pullD_apply (f : X ⟶ Y) (x : Y.HD i) :
    pullD i f x = (pull (dR K) f).H i x := rfl

@[simp] lemma pullD_id : pullD i (𝟙 X) = LinearMap.id := by
  ext; simp [pullD_apply]

@[simp] lemma pullD_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    pullD i (f ≫ g) = pullD i f ∘ₗ pullD i g := by
  ext; simp [pullD_apply]

lemma pullD_comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (x : Z.HD i) :
    pullD i (f ≫ g) x = pullD i f (pullD i g x) := by rw [pullD_comp]; rfl

@[simp] lemma pullD_zero : pullD i (0 : X ⟶ Y) = 0 := by ext; simp [pullD_apply]

@[simp] lemma pullD_add (f g : X ⟶ Y) :
    pullD i (f + g) = pullD i f + pullD i g := by ext; simp [pullD_apply]

def pullDAdd : (X ⟶ Y) →+ (Y.HD i →ₗ[K] X.HD i) where
  toFun := pullD i
  map_zero' := pullD_zero ..
  map_add' := pullD_add i

@[simp] lemma pullDAdd_apply (f : X ⟶ Y) :
    pullDAdd i f = pullD i f := rfl

@[simp] lemma pullD_neg (f : X ⟶ Y) : pullD i (-f) = -pullD i f :=
  map_neg (pullDAdd ..) _

@[simp] lemma pullD_sub (f g : X ⟶ Y) :
    pullD i (f - g) = pullD i f - pullD i g :=
  map_sub (pullDAdd ..) _ _

lemma pullD_sum {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    pullD i (∑ k ∈ s, f k) = ∑ k ∈ s, pullD i (f k) :=
  map_sum (pullDAdd ..) _ _

def pullDIso (e : X ≅ Y) : Y.HD i ≃ₗ[K] X.HD i :=
  .ofLinearMap (pullD i e.hom) (pullD i e.inv)
    (by rw [← pullD_comp, e.hom_inv_id, pullD_id])
    (by rw [← pullD_comp, e.inv_hom_id, pullD_id])

@[simp] lemma pullDIso_apply (e : X ≅ Y) (y : Y.HD i) :
    pullDIso i e y = pullD i e.hom y := rfl

@[simp] lemma pullDIso_symm_apply (e : X ≅ Y) (x : X.HD i) :
    (pullDIso i e).symm x = pullD i e.inv x := rfl

lemma pullD_bijective_of_isIso (f : X ⟶ Y) [IsIso f] :
    Function.Bijective (pullD i f) :=
  (pullDIso i (asIso f)).bijective

end

variable {A B : SchFT K}

section Shift

variable (X)

def shiftD (h : s + j = i) : (X.shift s).HD i ≃ₗ[K] X.HD j :=
  X.HShiftLinear _ K h

variable (h : s + j = i)

lemma shiftD_apply (x) : X.shiftD h x = X.HShift (dR K) h x := rfl

lemma shiftD_symm_apply (x) :
    (X.shiftD h).symm x = (X.HShift (dR K) h).symm x := rfl

variable {X}

lemma shiftD_pullD (f : X ⟶ Y) (x) :
    X.shiftD h (pullD i (shiftMap f s) x) =
      pullD j f (Y.shiftD h x) :=
  HShift_naturality _ h f x

variable (X)

lemma shiftD_zero (x) :
    X.shiftD (zero_add i) (pullD i X.shiftZeroIso.hom x) = x :=
  HShift_zero _ x

lemma shiftD_add {t k : ℤ} (h' : t + i = k)
    (x : ((X.shift s).shift t).HD k) :
    X.shiftD (by omega) (pullD k (X.shiftAddIso s t).hom x) =
      X.shiftD h ((X.shift s).shiftD h' x) :=
  HShift_add (s := s) _ h h' x

end Shift

section Single

def singleD (i : ℤ) (A : SchFT K) :
    (single A).HD i ≃ₗ[K] ((dR K).obj (op A)).H i :=
  { Cx.isoHEquiv (cohSingleIso _ A) i with
    map_smul' := (cohSingleIso_linear _ K A).H_smul }

lemma singleD_apply (x) :
    singleD i A x = (cohSingleIso (dR K) A).hom.H i x := rfl

lemma singleD_symm_apply (x) :
    (singleD i A).symm x = (cohSingleIso (dR K) A).inv.H i x := rfl

lemma singleD_pullD (f : A ⟶ B) (x) :
    singleD i A (pullD i (singleMap f) x) =
      ((dR K).map f.op).H i (singleD i B x) :=
  Cx.square_H_apply (cohSingleIso_naturality (dR K) f) x

end Single

section Cone

/-- Connecting homomorphism in the cone sequence. -/
def δD (f : X ⟶ Y) (h : i+1=j) : X.HD i →ₗ[K] (cone f).HD j where
  __ := coneδ (dR K) f h
  map_smul' := coneδ_smul _ K f h

lemma δD_apply (f : X ⟶ Y) (h : i+1=j) (x) :
    δD f h x = coneδ (dR K) f h x := rfl

lemma δD_eq (f : X ⟶ Y) (h : i+1=j) (x) :
    δD f h x = -pullD j (πCone f)
      ((X.shiftD ((add_comm 1 i).trans h)).symm x) := rfl

lemma exact_δD_pullD (f : X ⟶ Y) (h : i+1=j) :
    Function.Exact (δD f h) (pullD j (inCone f)) :=
  (coneLES (dR K) f).left h

lemma exact_pullD_pullD (f : X ⟶ Y) (i : ℤ) :
    Function.Exact (pullD i (inCone f)) (pullD i f) :=
  (coneLES (dR K) f).mid i

lemma exact_pullD_δD (f : X ⟶ Y) (h : i+1=j) :
    Function.Exact (pullD i f) (δD f h) :=
  (coneLES (dR K) f).right h

lemma δD_pullD {X' Y' : Cell (SchFT K)} (f : X ⟶ Y) (f' : X' ⟶ Y')
    (a : X ⟶ X') (b : Y ⟶ Y') (w) (h : i+1=j) (x) :
    δD f h (pullD i a x) =
      pullD j (coneMap f f' a b w) (δD f' h x) :=
  DFunLike.congr_fun ((coneLES_naturality (dR K) f f' a b w).comm_δ h) x

end Cone

/-! ## Extension of the ground field -/

namespace Along

variable {σ : K →+* L} {τ : L →+* M}
  {U V : Cell (SchFT L)} {W : Cell (SchFT M)}
  (f : Along U X (Sp.map σ))

/-- Pullback over `σ`. -/
def pullD (f : Along U X (Sp.map σ)) (i : ℤ) : X.HD i →ₛₗ[σ] U.HD i :=
  (f.pull (dRbase σ)).HSemilinear (f.pull_semilinear (dRbase_semi σ)) i

lemma pullD_apply (x : X.HD i) :
    f.pullD i x = (f.pull (dRbase σ)).H i x := rfl

lemma pullD_vert (a : X ⟶ Y) (i : ℤ) :
    ((vert a).cast Sp.map_id.symm).pullD i = Cell.pullD i a := by
  ext
  rw [pullD_apply, pull_cast_vert _ _ _ dRbase_id]
  rfl

lemma pullD_id (X : Cell (SchFT K)) (i : ℤ) :
    ((id X).cast Sp.map_id.symm).pullD i = LinearMap.id :=
  (pullD_vert (𝟙 X) i).trans (Cell.pullD_id i)

lemma pullD_comp (g : Along W U (Sp.map τ)) (x : X.HD i) :
    (g.comp' f _ (Sp.map_comp τ σ).symm).pullD i x = g.pullD i (f.pullD i x) := by
  rw [pullD_apply, pull_comp' _ _ _ _ _ _ _ (dRbase_comp σ τ), Cx.Hom.comp_H]
  rfl

lemma pullD_comp' (g : Along W U (Sp.map τ)) (ρ : K →+* M)
    (e : Sp.map τ ≫ Sp.map σ = Sp.map ρ) (x : X.HD i) :
    (g.comp' f _ e).pullD i x = g.pullD i (f.pullD i x) := by
  have : τ.comp σ = ρ := by
    simpa only [Sp.pre_map] using congrArg Sp.pre ((Sp.map_comp τ σ).trans e)
  subst ρ; exact pullD_comp f g x

lemma pullD_lcomp (a : V ⟶ U) (x : X.HD i) :
    (f.lcomp a).pullD i x = Cell.pullD i a (f.pullD i x) := by
  rw [pullD_apply, pull_lcomp, Cx.Hom.comp_H]; rfl

lemma pullD_rcomp (a : X ⟶ Y) (x : Y.HD i) :
    (f.rcomp a).pullD i x = f.pullD i (Cell.pullD i a x) := by
  rw [pullD_apply, pull_rcomp, Cx.Hom.comp_H]; rfl

variable {f} in
lemma Comm.pullD {g : Along V Y (Sp.map σ)} {a : U ⟶ V} {b : X ⟶ Y}
    (h : f.Comm g a b) (x : Y.HD i) :
    Cell.pullD i a (g.pullD i x) = f.pullD i (Cell.pullD i b x) :=
  Cx.square_H_apply (h.pull (dRbase σ)) x

lemma pullD_eq (x : X.HD i) :
    f.pullD i x = Cell.pullD i f.hom ((X.bc (Sp.map σ)).pullD i x) := by
  rw [pullD_apply, ← pull_bc_hom, Cx.Hom.comp_H]; rfl

@[simp] lemma pullD_zero (i : ℤ) : (0 : Along U X (Sp.map σ)).pullD i = 0 := by
  ext; simp [pullD_apply]

@[simp] lemma pullD_add (g : Along U X (Sp.map σ)) (i : ℤ) :
    (f + g).pullD i = f.pullD i + g.pullD i := by ext; simp [pullD_apply]

lemma shiftD_pullD (h : s + j = i) (x : (X.shift s).HD i) :
    U.shiftD h ((f.shift s).pullD i x) = f.pullD j (X.shiftD h x) :=
  HShift_pull (dRbase σ) f h x

variable {f} in
lemma δD_pullD {g : Along V Y (Sp.map σ)} {a : U ⟶ V} {b : X ⟶ Y}
    (h : f.Comm g a b) (w : i+1=j) (x : X.HD i) :
    δD a w (f.pullD i x) = (cone a b f g h).pullD j (δD b w x) :=
  DFunLike.congr_fun ((coneLES_pull (dRbase σ) h).comm_δ w) x

lemma singleD_pullD {T : SchFT L} (g : T.X ⟶ A.X) (hg : g ≫ A.π = T.π ≫ Sp.map σ)
    (x : (Cell.single A).HD i) :
    singleD i T ((single _ g hg).pullD i x) =
      (pullObj (dRbase σ) g hg).H i (singleD i A x) :=
  Cx.square_H_apply (pull_single (dRbase σ) g hg) x

end Along

/-! ## From naive cochains and from global forms -/

def fromN (X : Cell (SchFT K)) (i : ℤ) : (X.coh (N K)).H i →ₗ[K] X.HD i :=
  (X.cohNat (dRunit K)).HLinear (cohNat_linear dRunit_linear) i

lemma fromN_apply (x) : X.fromN i x = (X.cohNat (dRunit K)).H i x := rfl

lemma pullD_fromN (f : X ⟶ Y) (x) :
    pullD i f (Y.fromN i x) = X.fromN i ((pull (N K) f).H i x) :=
  Cx.square_H_apply (cohNat_naturality (dRunit K) f) x

lemma Along.pullD_fromN {σ : K →+* L} {U : Cell (SchFT L)} (f : Along U X (Sp.map σ)) (x) :
    f.pullD i (X.fromN i x) = U.fromN i ((f.pull (Nbase σ)).H i x) :=
  Cx.square_H_apply (f.pull_square (Nbase σ) (dRbase σ) (dRunit K) (dRunit L)
    (fun W => congrArg (fun a => Cx.NatX.app a (op W)) (dRunit_base σ).symm)).symm x

lemma shiftD_fromN (h : s+j=i) (x) :
    X.shiftD h ((X.shift s).fromN i x) = X.fromN j (X.HShift (N K) h x) :=
  HShift_nat _ h (dRunit K) x

lemma δD_fromN (f : X ⟶ Y) (h : i+1=j) (x) :
    δD f h (X.fromN i x) = (cone f).fromN j (coneδ (N K) f h x) :=
  DFunLike.congr_fun ((coneLES_nat _ f (dRunit K)).comm_δ h) x

lemma singleD_fromN (x) :
    singleD i A ((single A).fromN i x) =
      ((dRunit K).app (op A)).H i ((cohSingleIso (N K) A).hom.H i x) :=
  Cx.square_H_apply (cohSingleIso_nat _ (dRunit K) A) x

def fromForms (X : Cell (SchFT K)) (i : ℤ) : (X.coh (NΓ K)).H i →ₗ[K] X.HD i :=
  (X.cohNat (dRforms K)).HLinear (cohNat_linear dRforms_linear) i

lemma fromForms_apply (x) : X.fromForms i x = (X.cohNat (dRforms K)).H i x := rfl

lemma pullD_fromForms (f : X ⟶ Y) (x) :
    pullD i f (Y.fromForms i x) = X.fromForms i ((pull (NΓ K) f).H i x) :=
  Cx.square_H_apply (cohNat_naturality (dRforms K) f) x

lemma Along.pullD_fromForms {σ : K →+* L} {U : Cell (SchFT L)} (f : Along U X (Sp.map σ)) (x) :
    f.pullD i (X.fromForms i x) = U.fromForms i ((f.pull (NΓbase σ)).H i x) :=
  Cx.square_H_apply (f.pull_square (NΓbase σ) (dRbase σ) (dRforms K) (dRforms L)
    (fun W => congrArg (fun a => Cx.NatX.app a (op W)) (dRforms_base σ).symm)).symm x

lemma shiftD_fromForms (h : s+j=i) (x) :
    X.shiftD h ((X.shift s).fromForms i x) = X.fromForms j (X.HShift (NΓ K) h x) :=
  HShift_nat _ h (dRforms K) x

lemma δD_fromForms (f : X ⟶ Y) (h : i+1=j) (x) :
    δD f h (X.fromForms i x) = (cone f).fromForms j (coneδ (NΓ K) f h x) :=
  DFunLike.congr_fun ((coneLES_nat _ f (dRforms K)).comm_δ h) x

lemma singleD_fromForms (x) :
    singleD i A ((single A).fromForms i x) =
      ((dRforms K).app (op A)).H i ((cohSingleIso (NΓ K) A).hom.H i x) :=
  Cx.square_H_apply (cohSingleIso_nat _ (dRforms K) A) x

lemma fromForms_eq (x) :
    X.fromForms i x = X.fromN i ((X.cohNat (Ninto K)).H i x) := by
  rw [fromForms_apply, dRforms, cohNat_comp, Cx.Hom.comp_H]
  rfl

end Cell
end OAI.NumberTheory.Transcendence
