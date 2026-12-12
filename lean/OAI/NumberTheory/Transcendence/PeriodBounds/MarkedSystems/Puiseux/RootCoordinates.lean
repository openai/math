module

public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.Data.PNat.Basic

/-!
# Coordinate rings of root charts

`D : Tab A` specifies the open locus `D.d ≠ 0` containing the zero section
in the affine line. Its coordinate ring is `D.R` with coordinate `D.w`.
On deleting the zero section these become `D.L` and `D.z`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux

open Polynomial

@[ext] structure Tab (A : Type) [CommRing A] where
  d : A[X]
  clear : IsUnit (d.coeff 0)

namespace Tab

variable {A : Type} [CommRing A] (D : Tab A)

def R : Type := Localization.Away D.d

instance : CommRing D.R := inferInstanceAs (CommRing (Localization.Away D.d))

instance {S : Type*} [CommSemiring S] [Algebra S A[X]] : Algebra S D.R :=
  inferInstanceAs (Algebra S (Localization.Away D.d))

instance {S T : Type*} [CommSemiring S] [CommSemiring T]
    [Algebra S T] [Algebra S A[X]] [Algebra T A[X]] [IsScalarTower S T A[X]] :
    IsScalarTower S T D.R :=
  inferInstanceAs (IsScalarTower S T (Localization.Away D.d))

instance : IsLocalization.Away D.d D.R :=
  inferInstanceAs (IsLocalization.Away D.d (Localization.Away D.d))

instance : Algebra.Smooth A[X] D.R := .of_isLocalization_Away D.d

instance : Algebra.Smooth A D.R := by
  have : Algebra.Smooth A A[X] := .mk
  exact .comp A A[X] _

instance [Algebra ℚ A] [Algebra.Smooth ℚ A] : Algebra.Smooth ℚ D.R :=
  .comp ℚ A _

def w : D.R := algebraMap A[X] D.R X

def L : Type := Localization.Away D.w

instance : CommRing D.L := inferInstanceAs (CommRing (Localization.Away D.w))

instance {S : Type*} [CommSemiring S] [Algebra S D.R] : Algebra S D.L :=
  inferInstanceAs (Algebra S (Localization.Away D.w))

instance {S T : Type*} [CommSemiring S] [CommSemiring T]
    [Algebra S T] [Algebra S D.R] [Algebra T D.R] [IsScalarTower S T D.R] :
    IsScalarTower S T D.L :=
  inferInstanceAs (IsScalarTower S T (Localization.Away D.w))

instance : IsLocalization.Away D.w D.L :=
  inferInstanceAs (IsLocalization.Away D.w (Localization.Away D.w))

instance : Algebra.Smooth D.R D.L := .of_isLocalization_Away D.w

instance [Algebra ℚ A] [Algebra.Smooth ℚ A] : Algebra.Smooth ℚ D.L :=
  .comp ℚ D.R _

def z : D.L := algebraMap D.R D.L D.w

lemma z_unit : IsUnit D.z := IsLocalization.Away.algebraMap_isUnit _

variable {S : Type*} [CommRing S]

lemma extR {f g : D.R →+* S}
    (ha : ∀ a : A, f (algebraMap A _ a) = g (algebraMap A _ a))
    (hw : f D.w = g D.w) : f = g := by
  apply IsLocalization.ringHom_ext (Submonoid.powers D.d)
  refine Polynomial.ringHom_ext (fun a => ?_) hw
  rw [RingHom.comp_apply, RingHom.comp_apply, ← Polynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply]
  exact ha a

lemma extL {f g : D.L →+* S}
    (ha : ∀ a : A, f (algebraMap A _ a) = g (algebraMap A _ a))
    (hz : f D.z = g D.z) : f = g := by
  apply IsLocalization.ringHom_ext (Submonoid.powers D.w)
  refine D.extR (fun a => ?_) hz
  simpa only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply] using ha a

lemma clear_w : IsUnit (D.d.eval₂ (algebraMap A _) D.w) := by
  have : D.d.eval₂ (algebraMap A _) D.w =
      algebraMap A[X] _ D.d :=
    eval₂_algebraMap_X _ (IsScalarTower.toAlgHom ..)
  rw [this]
  exact IsLocalization.Away.algebraMap_isUnit D.d

lemma clear_z : IsUnit (D.d.eval₂ (algebraMap A _) D.z) := by
  rw [z, IsScalarTower.algebraMap_eq A D.R D.L, ← hom_eval₂]
  exact D.clear_w.map _

lemma clear_zero (x : A →+* S) : IsUnit (D.d.eval₂ x 0) := by
  rw [eval₂_at_zero]
  exact D.clear.map _

section
variable (x : A →+* S) (t : S) (ht : IsUnit (D.d.eval₂ x t))
include ht

def ptHom : D.R →+* S :=
  IsLocalization.Away.lift D.d (g := eval₂RingHom x t) ht

lemma ptHom_poly (p : A[X]) :
    D.ptHom x t ht (algebraMap A[X] _ p) = p.eval₂ x t :=
  IsLocalization.Away.lift_eq (g := eval₂RingHom x t) D.d _ _

@[simp] lemma ptHom_base (a : A) :
    D.ptHom x t ht (algebraMap A _ a) = x a := by
  rw [IsScalarTower.algebraMap_apply A A[X], ptHom_poly, Polynomial.algebraMap_eq, eval₂_C]

@[simp] lemma ptHom_w : D.ptHom x t ht D.w = t := by rw [w, ptHom_poly, eval₂_X]
end

def extend (f : D.R →+* S) (hw : IsUnit (f D.w)) : D.L →+* S :=
  IsLocalization.Away.lift D.w hw

@[simp] lemma extend_apply (f : D.R →+* S) (hw) (r : D.R) :
    D.extend f hw (algebraMap D.R _ r) = f r :=
  IsLocalization.Away.lift_eq _ _ _

section
variable (x : A →+* S) (t : S) (ht : IsUnit (D.d.eval₂ x t)) (hu : IsUnit t)
include ht hu

def ptHomL : D.L →+* S :=
  D.extend (D.ptHom x t ht) (by simpa using hu)

lemma ptHomL_R (r : D.R) :
    D.ptHomL x t ht hu (algebraMap D.R _ r) = D.ptHom x t ht r :=
  D.extend_apply ..

@[simp] lemma ptHomL_base (a : A) :
    D.ptHomL x t ht hu (algebraMap A _ a) = x a := by
  rw [IsScalarTower.algebraMap_apply A D.R, ptHomL_R, ptHom_base]

@[simp] lemma ptHomL_z : D.ptHomL x t ht hu D.z = t := by rw [z, ptHomL_R, ptHom_w]
end

section Power

variable (e : ℕ+)

/-- Pull back the open locus under w ↦ w^e. -/
def pow : Tab A where
  d := expand A e D.d
  clear := by
    have h := coeff_expand_mul e.pos D.d 0
    rw [zero_mul] at h
    rw [h]; exact D.clear

lemma eval₂_pow_d (x : A →+* S) (t : S) :
    (D.pow e).d.eval₂ x t = D.d.eval₂ x (t ^ (e : ℕ)) := by
  change (expand A e D.d).eval₂ _ _ = _
  rw [expand_eq_comp_X_pow, eval₂_comp, eval₂_pow, eval₂_X]

def toPowR : D.R →+* (D.pow e).R :=
  D.ptHom (algebraMap A _) ((D.pow e).w ^ (e : ℕ))
    (by rw [← eval₂_pow_d]; exact (D.pow e).clear_w)

@[simp] lemma toPowR_w : D.toPowR e D.w = (D.pow e).w ^ (e : ℕ) := D.ptHom_w ..

@[simp] lemma toPowR_base (a : A) :
    D.toPowR e (algebraMap A _ a) = algebraMap A _ a := D.ptHom_base ..

def toPow : D.L →+* (D.pow e).L :=
  D.extend ((algebraMap (D.pow e).R _).comp (D.toPowR e)) (by
    rw [RingHom.comp_apply, toPowR_w, map_pow]
    exact (D.pow e).z_unit.pow _)

lemma toPow_R (r : D.R) :
    D.toPow e (algebraMap D.R _ r) = algebraMap _ _ (D.toPowR e r) := by
  rw [toPow, extend_apply, RingHom.comp_apply]

@[simp] lemma toPow_z : D.toPow e D.z = (D.pow e).z ^ (e : ℕ) := by
  rw [z, z, toPow_R, toPowR_w, map_pow]

@[simp] lemma toPow_base (a : A) :
    D.toPow e (algebraMap A _ a) = algebraMap A _ a := by
  rw [IsScalarTower.algebraMap_apply A D.R, toPow_R, toPowR_base,
    ← IsScalarTower.algebraMap_apply]

end Power

end Tab

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux
