module

public import OAI.NumberTheory.Langlands.AdeleSplit
public import OAI.NumberTheory.Langlands.AdeleMap

import OAI.NumberTheory.Langlands.NumberField.InfinitePlace.Arch

/-!
# Archimedean scalars and the time section
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Idele

open Analysis.Langlands Langlands

open _root_.NumberField Langlands.NumberField
open scoped NNReal

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]

lemma archDegree_eq_finrank : archDegree K = Module.finrank ℚ K := by
  simp [archDegree, InfinitePlace.absDegree_comp, InfinitePlace.sum_mult_eq]

lemma sectionTime_infinite (t : Multiplicative ℝ) (v : InfinitePlace K) :
    (sectionTime K t v.toPlace).val =
      algebraMap ℝ _ (Real.exp (-t.toAdd / Module.finrank ℚ K)) := by
  rw [sectionTime_apply, split_apply', archScalar_infinite, scalarAt_val]
  congr 1
  rw [rpowHom_val, NNReal.coe_rpow, coe_negLogEquiv_symm_apply, ← Real.exp_mul,
    archDegree_eq_finrank, div_eq_mul_inv]

lemma map_archScalar (f : K →+* L) (x : ℝ≥0ˣ) :
    map f (archScalar K x) = archScalar L x := by
  ext (w|w)

  · change (map f (archScalar K x) w.toPlace).val = (archScalar L x w.toPlace).val
    rw [map_apply _ (Place.restrict_finite ..), archScalar_finite, archScalar_finite, map_one]
  · let v := w.comap f
    have h : w.toPlace.restrict f = v.toPlace := Place.restrict_infinite ..
    change (map f (archScalar K x) w.toPlace).val = (archScalar L x w.toPlace).val
    rw [map_apply _ h, archScalar_infinite, archScalar_infinite]
    rw [Units.coe_map, scalarAt_val, scalarAt_val]
    change Place.map f h (algebraMap ℝ _ x) = algebraMap ℝ _ x
    refine Rat.denseRange_cast.induction_on (x : ℝ) (isClosed_eq
      ((Place.continuous_map f h).comp (isometry_algebraMap _ _).continuous)
      (isometry_algebraMap _ _).continuous) ?_
    simp

lemma map_sectionTime_self (f : K →+* K) (t : Multiplicative ℝ) :
    map f (sectionTime K t) = sectionTime K t := by
  rw [sectionTime_apply, split_apply', map_archScalar]

end OAI.NumberTheory.Langlands.Idele
