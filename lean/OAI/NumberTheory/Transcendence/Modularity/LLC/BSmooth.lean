module
public import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
public import Mathlib.RingTheory.Smooth.Fiber


public section

open IsLocalRing

universe u

open scoped TensorProduct

namespace Algebra.FormallySmooth

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
 [IsLocalRing R] [IsLocalRing A] [IsLocalHom (algebraMap R A)]
 [IsNoetherianRing R] [Algebra.EssFiniteType R A]

lemma of_regular_fiber [PerfectField (ResidueField R)] [Module.Flat R A]
    (h : IsRegularLocalRing (A ⧸ (maximalIdeal R).map (algebraMap R A))) :
    FormallySmooth R A := by
  have : IsRegularLocalRing (ResidueField R ⊗[R] A) :=
    IsRegularLocalRing.of_ringEquiv
      (TensorProduct.quotIdealMapEquivQuotTensor A (maximalIdeal R)).toRingEquiv
  have : FormallySmooth (ResidueField R) (ResidueField R ⊗[R] A) := by
    rw [← RingHom.formallySmooth_algebraMap]
    apply RingHom.FormallySmooth.of_regular
    rw [RingHom.essFiniteType_algebraMap]
    infer_instance
  obtain ⟨S,M,_,_⟩ := (essFiniteType_iff_exists_subalgebra R A).mp inferInstance
  have : FinitePresentation R S := FinitePresentation.of_finiteType.mp inferInstance
  exact of_formallySmooth_residueField_tensor M

end Algebra.FormallySmooth

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X)

lemma smoothAt_of_regular_quotient [LocallyOfFiniteType f] [Flat f] [IsLocallyNoetherian Y]
    (hp : PerfectField (Y.residueField (f x)))
    (h : IsRegularLocalRing (X.Os x ⧸
      (maximalIdeal (Y.Os (f x))).map (f.mapOs x))) :
    f.SmoothAt x := by
  let := (f.mapOs x).toAlgebra
  have : PerfectField (ResidueField (Y.Os (f x))) := hp
  have : IsLocalHom (algebraMap (Y.Os (f x)) (X.Os x)) :=
    inferInstanceAs (IsLocalHom (f.mapOs x))
  have : Module.Flat (Y.Os (f x)) (X.Os x) := Flat.stalkMap f x
  have : Algebra.EssFiniteType (Y.Os (f x)) (X.Os x) := (f.fpAt x).essFiniteType
  have : IsNoetherianRing (Y.Os (f x)) :=
    inferInstanceAs (IsNoetherianRing (Y.presheaf.stalk (f x)))
  exact ⟨f.fpAt x, Algebra.FormallySmooth.of_regular_fiber _ _ h⟩

end AlgebraicGeometry.Scheme.Hom
