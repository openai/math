module

public import OAI.Yamabe.LowerBound.IdealTriangle.Coordinates
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import OAI.Yamabe.LowerBound.IdealTriangle.KleinDisk
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
Compute the area of the ideal triangle in cusp coordinates.
-/

namespace OAI

noncomputable section

namespace Yamabe.LowerBound.IdealTriangle
open Real MeasureTheory Filter Set

/-- Ideal triangle (in upper coordinates), including sides. -/
public def triangle : Set (ℝ × ℝ) :=
  {w | 0 < w.1 ∧ w.2 ∈ Icc (-1/4) (1/4) ∧ w.1^2 * (1/16 - w.2^2) ≤ 1}

public theorem triangle_pos : triangle ⊆ {w | 0 < w.1} := fun _ h => h.1

public theorem triangle_measurable : MeasurableSet triangle :=
  (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_Icc.preimage measurable_snd).inter
      (measurableSet_le ((measurable_fst.pow_const _).mul
        (measurable_const.sub (measurable_snd.pow_const _))) measurable_const))

public theorem PanelParametrization.maps_triangle {f} (h : PanelParametrization f) (i : Fin 3) :
    MapsTo (cuspCoordinates i ∘ f) panelCore triangle := by
  intro x hx
  let w := cuspCoordinates i (f x)
  have hw : 0 < w.1 := cuspCoordinates_pos i (h.mem_kleinDisk hx)
  have hb (j : Fin 3) : 0 ≤ SignType.sign (barycentric j (fromCuspCoordinates i w)) := by
    rw [fromCuspCoordinates_cuspCoordinates i (h.mem_kleinDisk hx), (h.preserves_side hx j).self_of_nhds, sign_nonneg_iff, barycentric]
    linarith [(hx j).1]
  have ha := hb (i+1)
  rw [barycentric_sign_fromCuspCoordinates_next _ hw, sign_nonneg_iff] at ha
  have hd := hb (i-1)
  rw [barycentric_sign_fromCuspCoordinates_prev _ hw, sign_nonneg_iff] at hd
  specialize hb i
  rw [barycentric_sign_fromCuspCoordinates, sign_nonneg_iff, sub_nonneg] at hb
  show w ∈ triangle
  exact ⟨hw, ⟨by linarith, by linarith⟩, hb⟩

private def height (t : ℝ) := 1 / √(1/16 - t^2)

private theorem fiber (t : ℝ) (ht : t ∈ Ioo (-1/4) (1/4)) :
    (fun p => (p, t)) ⁻¹' triangle ⊆ Ioc 0 (height t) := by
  have hp : 0 < 1/16 - t^2 := by nlinarith [ht.1, ht.2]
  rintro p ⟨hp0, -, h⟩
  refine ⟨hp0, ?_⟩
  rw [height, le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by norm_num)
  rwa [mul_pow, sq_sqrt hp.le, one_pow]

private theorem height_deriv (t : ℝ) (ht : t ∈ Ioo (-1/4) (1/4)) :
    HasDerivAt (fun t => arcsin (4*t)) (height t) t := by
  have h := Real.hasDerivAt_arcsin (x := 4*t) (by linarith [ht.1]) (by linarith [ht.2])
  convert! h.comp t ((hasDerivAt_id' t).const_mul 4) using 1
  rw [height, show 1 - (4*t)^2 = 4^2 * (1/16 - t^2) by ring,
    sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
  ring

public theorem triangle_area : volume triangle ≤ ENNReal.ofReal π := by
  change (volume.prod volume) triangle ≤ _
  rw [Measure.prod_apply_symm triangle_measurable]
  let s := Ioo (-1/4:ℝ) (1/4)
  let a (t : ℝ) := arcsin (4*t)
  have hm : MonotoneOn a s := by
    intro x _ y _ h
    exact monotone_arcsin (by gcongr)
  calc
    _ ≤ ∫⁻ t in s, ENNReal.ofReal (height t) := by
      rw [← lintegral_indicator measurableSet_Ioo]
      apply lintegral_mono_ae
      filter_upwards [Ioo_ae_eq_Icc (a := (-1/4:ℝ)) (b := (1/4:ℝ))] with t ht
      by_cases hs : t ∈ s
      · rw [indicator_of_mem hs]
        refine (measure_mono (fiber _ hs)).trans ?_
        rw [volume_Ioc, sub_zero]
      · have he : (fun p => (p, t)) ⁻¹' triangle = ∅ := by
          ext p
          exact iff_of_false (fun h => hs (Eq.mpr ht h.2.1)) (notMem_empty _)
        simp [he]
    _ = volume (a '' s) := lintegral_deriv_eq_volume_image_of_monotoneOn
      measurableSet_Ioo (fun t ht => (height_deriv t ht).hasDerivWithinAt) hm
    _ ≤ volume (Icc (-(π/2)) (π/2)) :=
      measure_mono (image_subset_iff.mpr fun _ _ => arcsin_mem_Icc _)
    _ = _ := by rw [volume_Icc]; congr 1; ring

end Yamabe.LowerBound.IdealTriangle

end

end OAI
