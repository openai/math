module

public import OAI.NumberTheory.Langlands.LocalWeil.Weil
public import OAI.ArithmeticGeometry.Langlands.ArchKernel.Sheets
import OAI.ArithmeticGeometry.Langlands.ArchKernel.Tail
import OAI.NumberTheory.Langlands.LocalWeil.Topology

/-!
# Basic facts about the symmetric archimedean law
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LocalWeil

open Langlands

open _root_.MeasureTheory Set Langlands.TimeGroup ArithmeticGeometry.Langlands.ArchKernel
open scoped ENNReal

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K]

/-- Real-valued time abbreviation for archimedean statements. -/
abbrev clock (w : LocalWeil K) := (ntime K w).toAdd

omit [IsArch K] in
@[fun_prop] lemma continuous_clock : Continuous (clock K) :=
  (ntime K).continuous.toAdd

lemma measurable_sheet : Measurable (sheet K) := (sheet K).continuous.measurable

lemma map_clock_archLaw :
    (archLaw K).map (clock K) =
      if absDegree K = 1 then (2 : ℝ≥0∞)⁻¹ •
        (plus.map (fun z => z.1.toAdd) + minus.map (fun z => z.1.toAdd))
      else plus.map (fun z => z.1.toAdd) := by
  unfold archLaw
  have hc := (continuous_clock K).measurable
  split
  · rw [Measure.map_smul _ hc.aemeasurable, Measure.map_add _ _ hc,
        Measure.map_map hc (measurable_sheet K),
        Measure.map_map hc (continuous_sheetJ K).measurable]
    simp only [Function.comp_def, clock, ntime_sheet, ntime_sheetJ]
  · rw [Measure.map_map hc (measurable_sheet K)]
    simp only [Function.comp_def, clock, ntime_sheet]

lemma ac_clock_archLaw : (archLaw K).map (clock K) ≪ volume := by
  rw [map_clock_archLaw, plus_map_time, minus_map_time]
  split
  · exact ((withDensity_absolutelyContinuous _ _).add_left
      (withDensity_absolutelyContinuous _ _)).smul_left _
  · exact withDensity_absolutelyContinuous _ _

lemma archLaw_tail {δ : ℝ} (h : 0 < δ) (h' : δ ≤ 1) :
    archLaw K {w | δ < |clock K w|} ≤ ENNReal.ofReal (8 * Real.log (2 / δ)) := by
  let s := {x : ℝ | δ < |x|}
  have hs : MeasurableSet s := measurableSet_lt measurable_const (by fun_prop)
  have hm : Measurable (fun z : TimeGroup Circle => z.1.toAdd) :=
    continuous_fst.toAdd.measurable
  change archLaw K (clock K ⁻¹' s) ≤ _
  rw [← Measure.map_apply (continuous_clock K).measurable hs, map_clock_archLaw]
  split
  · rw [Measure.smul_apply, Measure.add_apply, smul_eq_mul, Measure.map_apply hm hs,
        Measure.map_apply hm hs]
    refine le_trans (mul_le_mul_right (add_le_add (plus_time_tail h h') (minus_time_tail h h')) _) ?_
    rw [← two_mul, ENNReal.inv_mul_cancel_left (by simp) (by simp)]
  · rw [Measure.map_apply hm hs]
    exact plus_time_tail h h'

lemma archLaw_tail_lt_top {δ : ℝ} (h : 0 < δ) :
    archLaw K {w | δ < |clock K w|} < ⊤ :=
  lt_of_le_of_lt (le_trans (measure_mono (fun _ hw => (min_le_left _ (1 : ℝ)).trans_lt hw))
    (archLaw_tail K (lt_min h zero_lt_one) (min_le_right _ _))) ENNReal.ofReal_lt_top

private def minusInv (z : TimeGroup Circle) : TimeGroup Circle :=
  (z.1⁻¹, (-1 : Circle) * z.2)

private lemma inv_sheetJ (h : absDegree K = 1) (z : TimeGroup Circle) :
    (sheetJ K z)⁻¹ = sheetJ K (minusInv z) := by
  apply inv_eq_of_mul_eq_one_left
  have hp : polar (minusInv z) = (-1 : ℂˣ) * (star (polar z))⁻¹ := by
    apply Units.ext
    simp only [minusInv, polar_coe, toAdd_inv, neg_div, Real.exp_neg, Circle.coe_mul,
      show ((-1 : Circle) : ℂ) = -1 by rfl, Units.val_mul, Units.val_neg, Units.val_one,
      Units.val_inv_eq_inv_val,
      show ((star (polar z) : ℂˣ) : ℂ) = star (polar z : ℂ) by rfl,
      Complex.star_def, map_mul, Complex.conj_ofReal, ← Circle.coe_inv_eq_conj,
      Circle.coe_inv, Complex.ofReal_inv]
    rw [mul_inv, inv_inv]; ring
  unfold sheetJ
  rw [sheet_apply, sheet_apply, ← mul_assoc, mul_assoc _ (j K), j_mul_ofComplex h,
    ← mul_assoc, mul_assoc _ (j K), ← pow_two, j_sq h, ← map_mul, ← map_mul,
    hp, inv_mul_cancel_right]
  simp

open Measure in
instance : Measure.IsInvInvariant (archLaw K) := by
  have hp : MeasurePreserving (Inv.inv) plus plus :=
    preserving_plus (measurePreserving_inv _) (by simp) (fun _ => Or.inr rfl)
  have hm : MeasurePreserving minusInv minus minus :=
    preserving_minus ((measurePreserving_inv _).prod (measurePreserving_mul_left _ _))
      (by simp [minusInv])
  have pe : (plus.map (sheet K)).map Inv.inv = plus.map (sheet K) := by
    rw [Measure.map_map measurable_inv (measurable_sheet K),
       show Inv.inv ∘ sheet K = sheet K ∘ Inv.inv by ext; simp,
       ← Measure.map_map (measurable_sheet K) measurable_inv, hp.map_eq]
  constructor
  change (archLaw K).map _ = _
  unfold archLaw
  split
  · next h =>
    rw [Measure.map_smul _ measurable_inv.aemeasurable, Measure.map_add _ _ measurable_inv, pe,
        Measure.map_map measurable_inv (continuous_sheetJ K).measurable,
        show Inv.inv ∘ sheetJ K = sheetJ K ∘ minusInv from funext (inv_sheetJ K h),
        ← Measure.map_map (continuous_sheetJ K).measurable hm.measurable, hm.map_eq]
  · exact pe

lemma integrableOn_archLaw {δ : ℝ} (hδ : 0 < δ)
    {h : ℝ → ℂ} (hh : Continuous h) (hc : HasCompactSupport h)
    {f : LocalWeil K → ℂ} (hf : Continuous f) :
    IntegrableOn (fun w => h (clock K w) * f w) {w | δ < |clock K w|} (archLaw K) := by
  have hc' : HasCompactSupport (fun w => h (clock K w)) :=
    HasCompactSupport.of_support_subset_isCompact
      ((isProperMap_ntime K).isCompact_preimage
        (K := Multiplicative.toAdd ⁻¹' tsupport h) hc)
      (fun _ hw => subset_tsupport h hw)
  have : IsFiniteMeasure ((archLaw K).restrict {w | δ < |clock K w|}) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact archLaw_tail_lt_top K hδ⟩
  exact ((hh.comp (continuous_clock K)).mul hf).integrable_of_hasCompactSupport hc'.mul_right

end OAI.NumberTheory.Langlands.LocalWeil
