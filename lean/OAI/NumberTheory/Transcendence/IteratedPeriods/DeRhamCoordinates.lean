module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.GaussManinBundle

/-!
# Coordinates in a Betti frame

The period map in Betti coordinates is obtained from the inverse comparison
matrix and evaluation of the coordinates of a de Rham section.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.CohomologyFamily

open AlgebraicGeometry CategoryTheory Groups Cell Geo Module Matrix

variable {ι n : Type} [Fintype ι] {B : RationalPrincipalOpen ι}
  (X : CohomologyFamily B) [Fintype n] (cal : FamilyCalibration) {x : B.domain} (b : X.Mark n x)

include cal

lemma vec_bijective : Function.Bijective (X.vec b) := by
  classical
  exact ((cal X).well n).vec_bij _

lemma vec_coords (v) : X.vec b (X.coords b v) = v := by
  rw [coords,dite_eq_left (X.vec_bijective cal b)]
  exact (LinearEquiv.ofBijective _ (X.vec_bijective cal b)).apply_symm_apply v

lemma coords_vec (v) : X.coords b (X.vec b v) = v :=
  (X.vec_bijective cal b).injective (X.vec_coords cal b _)

lemma vec_periodCoordinates (s) : X.vec b (X.periodCoordinates b s) = X.period x s :=
  X.vec_coords cal b _

lemma spanMap_periodCoordinates (U : Submodule B.R X.HN) :
    U.spanMap (X.periodCoordinates b) = (U.spanMap (X.period x)).comap (X.vec b) := by
  have m : (U.spanMap (X.periodCoordinates b)).map (X.vec b) = U.spanMap (X.period x) := by
    rw [← Submodule.spanMap_eq_map, Submodule.spanMap_spanMap,
      show (X.vec b).comp (X.periodCoordinates b) = X.period x from LinearMap.ext (X.vec_periodCoordinates cal b)]
  rw [← m, Submodule.comap_map_eq_of_injective (X.vec_bijective cal b).injective]

section
variable [DecidableEq n] (e : X.Frame n)

lemma expresses : Expresses (X.comparison e b).val (fun i => X.castB x (b i))
    (fun i => X.period x (e i)) :=
  ⟨(((cal X).well n).displays e b _).mpr rfl⟩

lemma periodCoordinates_frame (j) :
    X.periodCoordinates b (e j) = fun i => (X.comparison e b)⁻¹.val i j :=
  (X.vec_bijective cal b).injective ((X.vec_periodCoordinates cal b _).trans
    ((X.expresses cal b e).inv.eq _))

lemma periodCoordinates_eq_mulVec (s) :
    X.periodCoordinates b s = (X.comparison e b)⁻¹.val *ᵥ fun i => B.evaluate x (e.repr s i) := by
  apply (X.vec_bijective cal b).injective
  rw [X.vec_periodCoordinates cal, X.vec_def, ← (X.expresses cal b e).inv.mulVec]
  simpa only [map_sum, map_smulₛₗ] using (congrArg (X.period x) (e.sum_repr s)).symm

lemma comparison_mulVec_periodCoordinates (s) :
    (X.comparison e b).val *ᵥ X.periodCoordinates b s = fun i => B.evaluate x (e.repr s i) := by
  rw [X.periodCoordinates_eq_mulVec cal b e, Matrix.mulVec_mulVec, Units.mul_inv, one_mulVec]

end

end OAI.NumberTheory.Transcendence.IteratedPeriods.CohomologyFamily
