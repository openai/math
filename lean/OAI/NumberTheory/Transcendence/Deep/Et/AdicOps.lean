module

public import OAI.NumberTheory.Transcendence.Deep.Et.Adic
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.CohOps

/-! # Étale cohomology of cells: compatibility with operations

Linear wrappers `Cell.shiftEX`, `Cell.singleEX`, `Cell.δEX`
(connecting map), mirroring `OAI.NumberTheory.Transcendence.Lefschetz.HSOps`. For pairs,
use just the cone API or go to cell cochains directly.

Also `...EtTowerX`, `...ETX`, etc. operations on the adic cohomology.
Identities are supplied at the tower level; to use at rational/integral
level, see example at end.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Cell

open Et


variable {C D : Type*} [Category* C] [Category* D]
  {X Y : Cell C} {A B : C}
  (F : C ⥤ Scheme.{0}) {G : C ⥤ Scheme.{0}}
  (K : C ⥤ D) (L : D ⥤ Scheme.{0})
  (R : Type*) [Ring R] {S : Type*} [Ring S] {i j s : ℤ}

section Shift

variable (X)

def shiftEX (h : s + j = i) : (X.shift s).HEX F R i ≃ₗ[R] X.HEX F R j :=
  X.HShiftLinear _ R h

variable (h : s + j = i)

lemma shiftEX_apply (x) : X.shiftEX F R h x = X.HShift (via F R) h x := rfl

lemma shiftEX_symm_apply (x) :
    (X.shiftEX F R h).symm x = (X.HShift (via F R) h).symm x := rfl

variable {X}

lemma shiftEX_pullEX (f : X ⟶ Y) (x) :
    X.shiftEX F R h (pullEX F R i (shiftMap f s) x) =
      pullEX F R j f (Y.shiftEX F R h x) :=
  HShift_naturality _ h f x

variable (X)

lemma shiftEX_natEX (τ : F ⟶ G) (x) :
    X.shiftEX F R h ((X.shift s).natEX R i τ x) =
      X.natEX R j τ (X.shiftEX G R h x) :=
  HShift_nat _ h (viaPull R τ) x

lemma shiftEX_postEX (a : R →+ S) (x) :
    X.shiftEX F S h ((X.shift s).postEX F i a x) =
      X.postEX F j a (X.shiftEX F R h x) :=
  HShift_nat _ h (viaPost F a) x

lemma shiftEX_zero (x) :
    X.shiftEX F R (zero_add i) (pullEX F R i X.shiftZeroIso.hom x) = x :=
  HShift_zero _ x

lemma shiftEX_mapEX_symm (x : (X.shift s).HEX (K ⋙ L) R i) :
    (X.map K).shiftEX L R h (pullEX L R i (X.mapShiftIso K s).inv
      (((X.shift s).mapEX K L R i).symm x)) =
      (X.mapEX K L R j).symm (X.shiftEX (K ⋙ L) R h x) :=
  HShift_along _ K h (Cx.NatX.id (K.op ⋙ via L R)) x

lemma shiftEX_add {t k : ℤ} (h' : t + i = k)
    (x : ((X.shift s).shift t).HEX F R k) :
    X.shiftEX F R (by omega) (pullEX F R k (X.shiftAddIso s t).hom x) =
      X.shiftEX F R h ((X.shift s).shiftEX F R h' x) :=
  HShift_add (s := s) _ h h' x

end Shift

section Single

def singleEX (i : ℤ) (A : C) :
    (single A).HEX F R i ≃ₗ[R] cohom R (F.obj A) i :=
  ofEtCxIso R i (cohSingleIso (via F R) A) (cohSingleIso_linear _ R A)

lemma singleEX_apply (x) :
    singleEX F R i A x = (cohSingleIso (via F R) A).hom.H i x := rfl

lemma singleEX_symm_apply (x) :
    (singleEX F R i A).symm x = (cohSingleIso (via F R) A).inv.H i x := rfl

lemma singleEX_pullEX (f : A ⟶ B) (x) :
    singleEX F R i A (pullEX F R i (singleMap f) x) =
      pullH R (F.map f) i (singleEX F R i B x) :=
  Cx.square_H_apply (cohSingleIso_naturality (via F R) f) x

lemma singleEX_natEX (τ : F ⟶ G) (x) :
    singleEX F R i A ((single A).natEX R i τ x) =
      pullH R (τ.app A) i (singleEX G R i A x) :=
  Cx.square_H_apply (cohSingleIso_nat _ (viaPull R τ) A) x

lemma singleEX_postEX (a : R →+ S) (x) :
    singleEX F S i A ((single A).postEX F i a x) =
      (post (F.obj A) a).H i (singleEX F R i A x) :=
  Cx.square_H_apply (cohSingleIso_nat _ (viaPost F a) A) x

lemma singleEX_mapEX_symm (x : (single A).HEX (K ⋙ L) R i) :
    singleEX L R i (K.obj A) (pullEX L R i (mapSingleIso K A).inv
      (((single A).mapEX K L R i).symm x)) = singleEX (K ⋙ L) R i A x := by
  have h := Cx.square_H_apply
    (cohSingleIso_along _ K (Cx.NatX.id (K.op ⋙ via L R)) A) x
  rw [Cx.Hom.comp_H, Cx.NatX.id_app, Cx.Hom.id_H] at h
  exact h

end Single

section Cone

/-- Connecting homomorphism in the cone sequence. -/
def δEX (f : X ⟶ Y) (h : i+1=j) : X.HEX F R i →ₗ[R] (cone f).HEX F R j where
  __ := coneδ (via F R) f h
  map_smul' := coneδ_smul _ R f h

lemma δEX_apply (f : X ⟶ Y) (h : i+1=j) (x) :
    δEX F R f h x = coneδ (via F R) f h x := rfl

lemma δEX_eq (f : X ⟶ Y) (h : i+1=j) (x) :
    δEX F R f h x = -pullEX F R j (πCone f)
      ((X.shiftEX F R ((add_comm 1 i).trans h)).symm x) := rfl

lemma exact_δEX_pullEX (f : X ⟶ Y) (h : i+1=j) :
    Function.Exact (δEX F R f h) (pullEX F R j (inCone f)) :=
  (coneLES (via F R) f).left h

lemma exact_pullEX_pullEX (f : X ⟶ Y) (i : ℤ) :
    Function.Exact (pullEX F R i (inCone f)) (pullEX F R i f) :=
  (coneLES (via F R) f).mid i

lemma exact_pullEX_δEX (f : X ⟶ Y) (h : i+1=j) :
    Function.Exact (pullEX F R i f) (δEX F R f h) :=
  (coneLES (via F R) f).right h

lemma δEX_pullEX {X' Y' : Cell C} (f : X ⟶ Y) (f' : X' ⟶ Y')
    (a : X ⟶ X') (b : Y ⟶ Y') (w) (h : i+1=j) (x) :
    δEX F R f h (pullEX F R i a x) =
      pullEX F R j (coneMap f f' a b w) (δEX F R f' h x) :=
  DFunLike.congr_fun ((coneLES_naturality (via F R) f f' a b w).comm_δ h) x

lemma δEX_natEX (f : X ⟶ Y) (τ : F ⟶ G) (h : i+1=j) (x) :
    δEX F R f h (X.natEX R i τ x) =
      (cone f).natEX R j τ (δEX G R f h x) :=
  DFunLike.congr_fun ((coneLES_nat _ f (viaPull R τ)).comm_δ h) x

lemma δEX_postEX (f : X ⟶ Y) (a : R →+ S) (h : i+1=j) (x) :
    δEX F S f h (X.postEX F i a x) =
      (cone f).postEX F j a (δEX F R f h x) :=
  DFunLike.congr_fun ((coneLES_nat _ f (viaPost F a)).comm_δ h) x

lemma δEX_mapEX_symm (f : X ⟶ Y) (h : i+1=j) (x) :
    δEX L R (mapMap K f) h ((X.mapEX K L R i).symm x) =
      pullEX L R j (mapConeIso K f).inv
        (((cone f).mapEX K L R j).symm (δEX (K ⋙ L) R f h x)) := by
  have g := (coneLES_along _ K f (Cx.NatX.id (K.op ⋙ via L R))).comm_δ h
  rw [Cx.Hom.comp_H] at g
  exact DFunLike.congr_fun g x

end Cone

open Deep
variable (p : ℕ) [Fact p.Prime]

section Shift

variable (X)

def shiftEtTowerX (h : s+j=i) :
    ((X.shift s).etTowerX F p i).Hom (X.etTowerX F p j) where
  f n := (X.shiftEX F (ZMod (p^n)) h).toLinearMap.toAddMonoidHom
  comm g x := (X.shiftEX_postEX F _ h ((ATower.base p).map g) x).symm

variable (h : s+j=i)

@[simp] lemma shiftEtTowerX_f (n : ℕ) :
    (X.shiftEtTowerX F p h).f n =
      (X.shiftEX F (ZMod (p^n)) h).toLinearMap.toAddMonoidHom := rfl

lemma shiftEtTowerX_bijective (n : ℕ) :
    Function.Bijective ((X.shiftEtTowerX F p h).f n) :=
  (X.shiftEX F (ZMod (p^n)) h).bijective

def shiftETZX : (X.shift s).ETZX F p i ≃ₗ[ℤ_[p]] X.ETZX F p j :=
  (X.shiftEtTowerX F p h).limEquiv (X.shiftEtTowerX_bijective F p h)

def shiftETX : (X.shift s).ETX F p i ≃ₗ[ℚ_[p]] X.ETX F p j :=
  (X.shiftEtTowerX F p h).ratEquiv (X.shiftEtTowerX_bijective F p h)

@[simp] lemma shiftETZX_apply (x) :
    X.shiftETZX F p h x = (X.shiftEtTowerX F p h).lim x := rfl
@[simp] lemma shiftETX_apply (x) :
    X.shiftETX F p h x = (X.shiftEtTowerX F p h).rat x := rfl

variable {X} in
lemma shiftEtTowerX_pullEtTowerX (f : X ⟶ Y) :
    (X.shiftEtTowerX F p h).comp (pullEtTowerX F p i (shiftMap f s)) =
      (pullEtTowerX F p j f).comp (Y.shiftEtTowerX F p h) :=
  ATower.Hom.ext fun n x => shiftEX_pullEX F (ZMod (p^n)) h f x

lemma shiftEtTowerX_natEtTowerX (τ : F ⟶ G) :
    (X.shiftEtTowerX F p h).comp ((X.shift s).natEtTowerX p i τ) =
      (X.natEtTowerX p j τ).comp (X.shiftEtTowerX G p h) :=
  ATower.Hom.ext fun n x => X.shiftEX_natEX F (ZMod (p^n)) h τ x

lemma shiftEtTowerX_zero :
    (X.shiftEtTowerX F p (zero_add i)).comp (pullEtTowerX F p i X.shiftZeroIso.hom) =
      ATower.Hom.id _ :=
  ATower.Hom.ext fun n x => X.shiftEX_zero F (ZMod (p^n)) x

lemma shiftEtTowerX_add {t k : ℤ} (h' : t + i = k) :
    (X.shiftEtTowerX F p (by omega)).comp (pullEtTowerX F p k (X.shiftAddIso s t).hom) =
      (X.shiftEtTowerX F p h).comp ((X.shift s).shiftEtTowerX F p h') :=
  ATower.Hom.ext fun n x => X.shiftEX_add F (ZMod (p^n)) h h' x

lemma shiftEX_mapEX (x : ((X.shift s).map K).HEX L R i) :
    X.mapEX K L R j ((X.map K).shiftEX L R h
      (pullEX L R i (X.mapShiftIso K s).inv x)) =
      X.shiftEX (K ⋙ L) R h ((X.shift s).mapEX K L R i x) := by
  apply (X.mapEX K L R j).symm.injective
  rw [LinearEquiv.symm_apply_apply, ← shiftEX_mapEX_symm, LinearEquiv.symm_apply_apply]

lemma shiftEtTowerX_mapEtTowerX :
    (X.mapEtTowerX K L p j).comp (((X.map K).shiftEtTowerX L p h).comp
      (pullEtTowerX L p i (X.mapShiftIso K s).inv)) =
      (X.shiftEtTowerX (K ⋙ L) p h).comp ((X.shift s).mapEtTowerX K L p i) :=
  ATower.Hom.ext fun n x => X.shiftEX_mapEX K L (ZMod (p^n)) h x

end Shift

section Single

def singleEtTowerX (i : ℤ) (A : C) :
    ((single A).etTowerX F p i).Hom (Et.tower (F.obj A) p i) where
  f n := (singleEX F (ZMod (p^n)) i A).toLinearMap.toAddMonoidHom
  comm g x := (singleEX_postEX F _ ((ATower.base p).map g) x).symm

variable (i : ℤ) (A : C)

@[simp] lemma singleEtTowerX_f (n : ℕ) :
    (singleEtTowerX F p i A).f n =
      (singleEX F (ZMod (p^n)) i A).toLinearMap.toAddMonoidHom := rfl

lemma singleEtTowerX_bijective (n : ℕ) : Function.Bijective ((singleEtTowerX F p i A).f n) :=
  (singleEX F (ZMod (p^n)) i A).bijective

def singleETZX : (single A).ETZX F p i ≃ₗ[ℤ_[p]] cohomZ (F.obj A) p i :=
  (singleEtTowerX F p i A).limEquiv (singleEtTowerX_bijective F p i A)

def singleETX : (single A).ETX F p i ≃ₗ[ℚ_[p]] cohomQ (F.obj A) p i :=
  (singleEtTowerX F p i A).ratEquiv (singleEtTowerX_bijective F p i A)

@[simp] lemma singleETZX_apply (x) :
    singleETZX F p i A x = (singleEtTowerX F p i A).lim x := rfl
@[simp] lemma singleETX_apply (x) :
    singleETX F p i A x = (singleEtTowerX F p i A).rat x := rfl

variable {A} in
lemma singleEtTowerX_pullEtTowerX (f : A ⟶ B) :
    (singleEtTowerX F p i A).comp (pullEtTowerX F p i (singleMap f)) =
      (Et.pullTower p i (F.map f)).comp (singleEtTowerX F p i B) :=
  ATower.Hom.ext fun n x => singleEX_pullEX F (ZMod (p^n)) f x

lemma singleEtTowerX_natEtTowerX (τ : F ⟶ G) :
    (singleEtTowerX F p i A).comp ((single A).natEtTowerX p i τ) =
      (Et.pullTower p i (τ.app A)).comp (singleEtTowerX G p i A) :=
  ATower.Hom.ext fun n x => singleEX_natEX F (ZMod (p^n)) τ x

lemma singleEX_mapEX (x : ((single A).map K).HEX L R i) :
    singleEX L R i (K.obj A) (pullEX L R i (mapSingleIso K A).inv x) =
      singleEX (K ⋙ L) R i A ((single A).mapEX K L R i x) := by
  rw [← singleEX_mapEX_symm, LinearEquiv.symm_apply_apply]

lemma singleEtTowerX_mapEtTowerX :
    (singleEtTowerX L p i (K.obj A)).comp (pullEtTowerX L p i (mapSingleIso K A).inv) =
      (singleEtTowerX (K ⋙ L) p i A).comp ((single A).mapEtTowerX K L p i) :=
  ATower.Hom.ext fun n x => singleEX_mapEX K L (ZMod (p^n)) i A x

end Single

section Cone

def δEtTowerX (f : X ⟶ Y) (h : i+1=j) :
    (X.etTowerX F p i).Hom ((cone f).etTowerX F p j) where
  f n := (δEX F (ZMod (p^n)) f h).toAddMonoidHom
  comm g x := (δEX_postEX F _ f ((ATower.base p).map g) h x).symm

variable (f : X ⟶ Y) (h : i+1=j)

@[simp] lemma δEtTowerX_f (n : ℕ) :
    (δEtTowerX F p f h).f n = (δEX F (ZMod (p^n)) f h).toAddMonoidHom := rfl

@[simp] abbrev δETZX : X.ETZX F p i →ₗ[ℤ_[p]] (cone f).ETZX F p j :=
  (δEtTowerX F p f h).lim

@[simp] abbrev δETX : X.ETX F p i →ₗ[ℚ_[p]] (cone f).ETX F p j :=
  (δEtTowerX F p f h).rat

lemma δEX_shiftEX (x : (X.shift 1).HEX F R j) :
    δEX F R f h (X.shiftEX F R ((add_comm 1 i).trans h) x) =
      -pullEX F R j (πCone f) x := by
  rw [δEX_eq, LinearEquiv.symm_apply_apply]

lemma δEtTowerX_shiftEtTowerX :
    (δEtTowerX F p f h).comp (X.shiftEtTowerX F p ((add_comm 1 i).trans h)) =
      -pullEtTowerX F p j (πCone f) :=
  ATower.Hom.ext fun n x => δEX_shiftEX F (ZMod (p^n)) f h x

lemma δEtTowerX_pullEtTowerX {X' Y' : Cell C} (f' : X' ⟶ Y')
    (a : X ⟶ X') (b : Y ⟶ Y') (w) :
    (δEtTowerX F p f h).comp (pullEtTowerX F p i a) =
      (pullEtTowerX F p j (coneMap f f' a b w)).comp (δEtTowerX F p f' h) :=
  ATower.Hom.ext fun n x => δEX_pullEX F (ZMod (p^n)) f f' a b w h x

lemma δEtTowerX_natEtTowerX (τ : F ⟶ G) :
    (δEtTowerX F p f h).comp (X.natEtTowerX p i τ) =
      ((cone f).natEtTowerX p j τ).comp (δEtTowerX G p f h) :=
  ATower.Hom.ext fun n x => δEX_natEX F (ZMod (p^n)) f τ h x

lemma δEX_mapEX (x : (X.map K).HEX L R i) :
    (cone f).mapEX K L R j (pullEX L R j (mapConeIso K f).hom
      (δEX L R (mapMap K f) h x)) =
      δEX (K ⋙ L) R f h (X.mapEX K L R i x) := by
  obtain ⟨y, rfl⟩ := (X.mapEX K L R i).symm.surjective x
  rw [δEX_mapEX_symm, ← pullEX_comp_apply]
  simp

lemma δEtTowerX_mapEtTowerX :
    ((cone f).mapEtTowerX K L p j).comp ((pullEtTowerX L p j (mapConeIso K f).hom).comp
      (δEtTowerX L p (mapMap K f) h)) =
      (δEtTowerX (K ⋙ L) p f h).comp (X.mapEtTowerX K L p i) :=
  ATower.Hom.ext fun n x => δEX_mapEX K L (ZMod (p^n)) f h x

lemma exact_δETZX_pullETZX [∀ n, Finite (X.HEX F (ZMod (p^n)) i)] :
    Function.Exact (δETZX F p f h) (pullETZX F p j (inCone f)) :=
  ATower.lim_exact _ _ (fun n => exact_δEX_pullEX F (ZMod (p^n)) f h)

lemma exact_pullETZX_pullETZX (i : ℤ) [∀ n, Finite ((cone f).HEX F (ZMod (p^n)) i)] :
    Function.Exact (pullETZX F p i (inCone f)) (pullETZX F p i f) :=
  ATower.lim_exact _ _ (fun n => exact_pullEX_pullEX F (ZMod (p^n)) f i)

lemma exact_pullETZX_δETZX [∀ n, Finite (Y.HEX F (ZMod (p^n)) i)] :
    Function.Exact (pullETZX F p i f) (δETZX F p f h) :=
  ATower.lim_exact _ _ (fun n => exact_pullEX_δEX F (ZMod (p^n)) f h)

lemma exact_δETX_pullETX [∀ n, Finite (X.HEX F (ZMod (p^n)) i)] :
    Function.Exact (δETX F p f h) (pullETX F p j (inCone f)) :=
  ATower.Hom.rat_exact _ _ (fun n => exact_δEX_pullEX F (ZMod (p^n)) f h)

lemma exact_pullETX_pullETX (i : ℤ) [∀ n, Finite ((cone f).HEX F (ZMod (p^n)) i)] :
    Function.Exact (pullETX F p i (inCone f)) (pullETX F p i f) :=
  ATower.Hom.rat_exact _ _ (fun n => exact_pullEX_pullEX F (ZMod (p^n)) f i)

lemma exact_pullETX_δETX [∀ n, Finite (Y.HEX F (ZMod (p^n)) i)] :
    Function.Exact (pullETX F p i f) (δETX F p f h) :=
  ATower.Hom.rat_exact _ _ (fun n => exact_pullEX_δEX F (ZMod (p^n)) f h)

end Cone

-- Example: deriving naturality identities at rational level.
example (g : A ⟶ B) (x : (single B).ETX F p i) :
    singleETX F p i A (pullETX F p i (singleMap g) x) =
      pullQ p i (F.map g) (singleETX F p i B x) := by
  have eq := singleEtTowerX_pullEtTowerX F p i g
  simpa using DFunLike.congr_fun (congrArg ATower.Hom.rat eq) x

end OAI.NumberTheory.Transcendence.Cell
