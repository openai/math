module

public import OAI.NumberTheory.Transcendence.Groups.Group.Model
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.MvPolynomial

/-!
# The general linear group over coefficient algebras

Localizing the polynomial ring at the determinant gives the coordinate
ring of the general linear group. Its polynomial relations vanish at
every invertible genericMatrix over any coefficient algebra.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups
namespace GeneralLinearCoordinates

open Matrix

variable (R n : Type) [CommRing R] [Fintype n] [DecidableEq n]

abbrev detPolynomial := (mvPolynomialX n n R).det

abbrev CoordinateRing := Localization.Away (detPolynomial R n)

def genericMatrix : GL n (CoordinateRing R n) :=
  ((isUnit_iff_isUnit_det ((algebraMap _ (CoordinateRing R n)).mapMatrix
    (mvPolynomialX n n R))).mpr (by
      rw [← RingHom.map_det]
      exact IsLocalization.Away.algebraMap_isUnit (detPolynomial R n))).unit

variable {n} {A : Type*} [CommRing A] [Algebra R A]

def eval (g : GL n A) : CoordinateRing R n →ₐ[R] A := by
  let f : MvPolynomial (n × n) R →ₐ[R] A := MvPolynomial.aeval (fun i => g.val i.1 i.2)
  have he : f.mapMatrix (mvPolynomialX n n R) = g.val :=
    Matrix.ext fun _ _ => MvPolynomial.aeval_X ..
  have hdet : IsUnit (f (detPolynomial R n)) := by
    rw [detPolynomial, AlgHom.map_det, he]
    exact (isUnit_iff_isUnit_det _).mp g.isUnit
  refine IsLocalization.liftAlgHom (M := Submonoid.powers (detPolynomial R n)) (f := f) ?_
  intro y
  obtain ⟨k, hk⟩ := y.property
  rw [← hk, map_pow]
  exact hdet.pow k

theorem eval_algebraMap (g : GL n A) (f : MvPolynomial (n × n) R) :
    eval R g (algebraMap _ _ f) = MvPolynomial.aeval (fun i => g.val i.1 i.2) f := by
  rw [eval, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  rfl

theorem eval_genericMatrix (g : GL n A) :
    GeneralLinearGroup.map (eval R g).toRingHom (genericMatrix R n) = g := by
  ext i j
  change eval R g (algebraMap _ _ (MvPolynomial.X (R := R) (i, j))) = _
  rw [eval_algebraMap, MvPolynomial.aeval_X]

theorem ext {f g : CoordinateRing R n →ₐ[R] A}
    (h : GeneralLinearGroup.map f.toRingHom (genericMatrix R n) =
        GeneralLinearGroup.map g.toRingHom (genericMatrix R n)) : f = g := by
  apply IsLocalization.algHom_ext (Submonoid.powers (detPolynomial R n))
  apply MvPolynomial.algHom_ext
  rintro ⟨i, j⟩
  exact congrArg (fun t : GL n A => t.val i j) h

variable [Algebra R ℂ]

theorem eq_zero_of_eval_eq_zero (hR : Function.Injective (algebraMap R ℂ))
    {x : CoordinateRing R n} (h : ∀ g : GL n ℂ, eval R g x = 0) : x = 0 := by
  obtain ⟨⟨a,b⟩, hxe⟩ := IsLocalization.surj (Submonoid.powers (detPolynomial R n)) x
  change x * algebraMap _ _ b.val = algebraMap _ _ a at hxe
  have ha : a = 0 := by
    apply MvPolynomial.map_injective _ hR
    rw [map_zero]
    refine MvPolynomial.eq_of_eval_eq_on_gl (fun g => ?_)
    rw [MvPolynomial.eval_map, map_zero]
    change MvPolynomial.aeval (fun i => g.val i.1 i.2) a = 0
    rw [← eval_algebraMap, ← hxe, map_mul, h, zero_mul]
  apply (IsLocalization.map_units (CoordinateRing R n) b).mul_right_cancel
  rw [hxe, ha, map_zero, zero_mul]

theorem genericMatrix_mem (hR : Function.Injective (algebraMap R ℂ)) :
    genericMatrix R n ∈ modelPoints R Set.univ _ := by
  intro p hp
  apply eq_zero_of_eval_eq_zero R hR
  intro g
  rw [← aeval_glEntries_map, eval_genericMatrix]
  exact hp g trivial

end GeneralLinearCoordinates

open Matrix GeneralLinearCoordinates

variable (R n : Type) [CommRing R] [Fintype n] [DecidableEq n] [Algebra R ℂ]

theorem modelPoints_univ (hR : Function.Injective (algebraMap R ℂ))
    (A : Type*) [CommRing A] [Algebra R A] :
    modelPoints R (Set.univ : Set (GL n ℂ)) A = Set.univ := by
  apply Set.eq_univ_of_forall
  intro g
  exact (eval_genericMatrix R g) ▸ modelPoints.map_mem _ (genericMatrix_mem R hR)

/-- Equivalence of GL model coordinates with the determinant localization,
matching the generic matrices. -/
theorem modelCoordsEquivGL (hR : Function.Injective (algebraMap R ℂ)) :
    ∃ e : modelCoords R (Set.univ : Set (GL n ℂ)) ≃ₐ[R] CoordinateRing R n,
      GeneralLinearGroup.map e.toAlgHom.toRingHom (modelCoords.gl R _) = genericMatrix R n := by
  let f := modelPoints.eval (s := Set.univ) ⟨genericMatrix R n, genericMatrix_mem R hR⟩
  have hf : GeneralLinearGroup.map f.toRingHom (modelCoords.gl R _) = genericMatrix R n :=
    modelPoints.eval_gl _
  let g := eval R (modelCoords.gl R (Set.univ : Set (GL n ℂ)))
  have hg : GeneralLinearGroup.map g.toRingHom (genericMatrix R n) = modelCoords.gl R _ :=
    eval_genericMatrix ..
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_, hf⟩
  · apply GeneralLinearCoordinates.ext
    exact (congrArg (GeneralLinearGroup.map f.toRingHom) hg).trans hf
  · apply modelCoords.hom_ext
    exact (congrArg (GeneralLinearGroup.map g.toRingHom) hf).trans hg

end OAI.NumberTheory.Transcendence.Groups
