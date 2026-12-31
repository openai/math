module

public import OAI.NumberTheory.Langlands.LocalKernel
public import OAI.NumberTheory.Langlands.FiniteOffOne

/-!
# Basic facts about the local kernel
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory Set
open scoped NNReal ENNReal

variable (K : Type) [NontriviallyNormedField K] [LocalFld K]

private theorem modulus_ne {x : Kˣ} (hx : x ≠ 1) :
    modulus K (1 - x) ≠ 0 :=
  (map_ne_zero _).mpr (sub_ne_zero.mpr fun e => hx (Units.ext e.symm))

theorem localWeight_pos {x : Kˣ} (hx : x ≠ 1) : 0 < localWeight K x :=
  div_pos (mul_pos (localStep_pos K) (NNReal.sqrt_pos.mpr
    (NNReal.coe_pos.mp (modulus_coe_pos K x)))) (pos_iff_ne_zero.mpr (modulus_ne K hx))

theorem continuousOn_localWeight : ContinuousOn (localWeight K) {1}ᶜ :=
  (continuous_const.mul (NNReal.continuous_sqrt.comp ((continuous_modulus K).comp
    Units.continuous_val))).continuousOn.div
      ((continuous_modulus K).comp (continuous_const.sub Units.continuous_val)).continuousOn
      fun _ => modulus_ne K

variable [MeasurableSpace K] [BorelSpace K]

theorem measurable_localWeight : Measurable (localWeight K) :=
  (continuous_const.mul (NNReal.continuous_sqrt.comp ((continuous_modulus K).comp
    Units.continuous_val))).measurable.div
      ((continuous_modulus K).comp (continuous_const.sub Units.continuous_val)).measurable

instance : NullSingletonClass (mulHaar K) := by
  have : (nhdsWithin (1 : Kˣ) {1}ᶜ).NeBot := by
    apply (Filter.map_neBot_iff Units.val).mp
    have he : ({1}ᶜ : Set Kˣ) = Units.val ⁻¹' {1}ᶜ := by
      ext x
      change (¬ x = 1) ↔ ¬ x.val = (1 : Kˣ).val
      exact not_congr ⟨congrArg Units.val, Units.ext⟩
    rw [he, Units.isOpenEmbedding_val.map_nhdsWithin_preimage_eq]
    exact inferInstanceAs (nhdsWithin (1 : K) {1}ᶜ).NeBot
  infer_instance

theorem localKernel_absolutelyContinuous : localKernel K ≪ mulHaar K :=
  withDensity_absolutelyContinuous ..

theorem absolutelyContinuous_localKernel : mulHaar K ≪ localKernel K := by
  have h : ∀ᵐ x ∂mulHaar K, x ≠ 1 := by simp [ae_iff]
  exact withDensity_absolutelyContinuous'
    (measurable_localWeight K).coe_nnreal_ennreal.aemeasurable <|
      h.mono fun x hx => ENNReal.coe_ne_zero.mpr (localWeight_pos K hx).ne'

instance : NullSingletonClass (localKernel K) := by
  unfold localKernel
  infer_instance

instance : Measure.IsOpenPosMeasure (localKernel K) :=
  ⟨fun _ hs h e => (hs.measure_pos (mulHaar K) h).ne'
    (absolutelyContinuous_localKernel K e)⟩

theorem finiteOffOne_localKernel : FiniteOffOne (localKernel K) where
  zero := measure_singleton _
  lt_top {s} hs h := by
    obtain ⟨a, ha⟩ := hs.bddAbove_image ((continuousOn_localWeight K).mono
      (subset_compl_singleton_iff.mpr h))
    rw [localKernel, withDensity_apply _ hs.measurableSet]
    calc
      _ ≤ ∫⁻ _ in s, (a : ℝ≥0∞) ∂mulHaar K := setLIntegral_mono' hs.measurableSet
            fun x hx => ENNReal.coe_le_coe.mpr (ha (mem_image_of_mem _ hx))
      _ = a * mulHaar K s := setLIntegral_const ..
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top hs.measure_lt_top

instance : SigmaFinite (localKernel K) :=
  (finiteOffOne_localKernel K).sigmaFinite

end OAI.NumberTheory.Langlands
