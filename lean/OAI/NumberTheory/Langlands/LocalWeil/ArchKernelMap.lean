module

public import OAI.NumberTheory.Langlands.LocalWeil.Weil
public import OAI.NumberTheory.Langlands.LocalKernel
public import OAI.NumberTheory.Langlands.LocalWeil.Class
import OAI.NumberTheory.Langlands.LocalWeil.KernelWeight
import OAI.NumberTheory.Langlands.LocalKernelBasic

/-!
# Class-map image of the symmetric Weil law
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace LocalWeil

open _root_.MeasureTheory Set TimeGroup ArithmeticGeometry.Langlands.ArchKernel Function
open scoped ENNReal

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]

variable [MeasurableSpace K] [BorelSpace K]

omit [IsArch K] in
private lemma push {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : X → Kˣ} (hf : Measurable f) {w : X → ℝ} (hw : ∀ x, (localWeight K (f x) : ℝ) = w x) :
    (μ.map f).withDensity (fun a => localWeight K a) =
      (μ.withDensity (fun x => ENNReal.ofReal (w x))).map f := by
  ext s hs
  rw [withDensity_apply _ hs,Measure.restrict_map hf hs,
    lintegral_map (measurable_localWeight K).coe_nnreal_ennreal hf,
    Measure.map_apply hf hs,withDensity_apply _ (hf hs)]
  simp [← hw]


variable (K)

theorem map_archLaw : (archLaw K).map (classArith K) = localKernel K := by
  have hm := (map_continuous (classArith K)).measurable
  have hs := (map_continuous (sheet K)).measurable
  rw [localKernel, archLaw]
  rcases absDegree_arch K with h|h
  · let t (z : TimeGroup Circle) := z.1.toAdd
    have ht : Measurable t := measurable_fst
    have hp := (continuous_realPos (K := K)).measurable
    have hn := (continuous_realNeg (K := K)).measurable
    have ep : classArith K ∘ sheet K = realPos K ∘ t := funext (classArith_sheet_real h)
    have en : classArith K ∘ sheetJ K = realNeg K ∘ t := funext (classArith_sheetJ h)
    rw [ite_eq_left h, Measure.map_smul _ hm.aemeasurable, Measure.map_add _ _ hm, Measure.map_map hm hs,
      Measure.map_map hm (continuous_sheetJ K).measurable,
      ← haar_real h,withDensity_smul_measure,withDensity_add_measure,
      push hp (weight_realPos h), push hn (weight_realNeg h),← plus_map_time,← minus_map_time,
      Measure.map_map hp ht, Measure.map_map hn ht,ep,en]
  · have hn : absDegree K ≠ 1 := by omega
    rw [ite_eq_right hn,Measure.map_map hm hs,← haar_complex h,push (hm.comp hs) (weight_complex h)]
    rfl

end OAI.NumberTheory.Langlands.LocalWeil
