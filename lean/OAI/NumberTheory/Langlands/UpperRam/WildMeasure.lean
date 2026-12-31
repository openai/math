module

public import OAI.NumberTheory.Langlands.KernelDefs
import OAI.MeasureTheory.Langlands.SubgroupHaarMeasurability

/-!
# Wild measure formulas
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory Topology Set
open scoped Pointwise ENNReal
open Filter

namespace UpperRam

open MeasureTheory.Langlands

variable (W : Type*) [Group W] [TopologicalSpace W] [WeilDegree W]
  [MeasurableSpace W] [BorelSpace W]
  [UpperRam W] [T2Space W] [SecondCountableTopology W] [LocallyCompactSpace W]

lemma measurable_subHaar_ram : Measurable (fun r => subHaar (ram (W := W) r)) :=
  measurable_subHaar antitone (compact_ram W)

lemma wildMeasure_eq_bind :
    wildMeasure W = (volume.restrict (Ioi 0)).bind (fun r ↦ subHaar (ram r)) :=
  bindOrZero_eq_bind (measurable_subHaar_ram W).aemeasurable

lemma wildMeasure_apply {S : Set W} (hS : MeasurableSet S) :
    wildMeasure W S = ∫⁻ r in Ioi 0, subHaar (ram r) S := by
  rw [wildMeasure_eq_bind]
  exact Measure.bind_apply hS (measurable_subHaar_ram W).aemeasurable

lemma wildMeasure_le {S : Set W} (hS : MeasurableSet S) {a : ℝ}
    (he : ∀ r > a, Disjoint S (ram (W := W) r : Set W)) :
    wildMeasure W S ≤ ENNReal.ofReal a := by
  rw [wildMeasure_apply _ hS]
  calc
    _ ≤ ∫⁻ r in Ioi 0, (Iic a).indicator (fun _ => (1 : ℝ≥0∞)) r := by
      apply lintegral_mono
      intro r
      by_cases h : r ≤ a
      · have := prob_subHaar (compact_ram W r)
        simpa [h] using measure_mono (μ := subHaar (ram r)) (subset_univ S)
      · have h0 : ∀ᵐ x ∂subHaar (ram r), x ∉ S :=
          (ae_subHaar _).mono fun _ hx hxs => disjoint_left.mp (he r (lt_of_not_ge h)) hxs hx
        have h0' : subHaar (ram r) S = 0 := by simpa [ae_iff] using h0
        exact h0'.le.trans bot_le
    _ = _ := by
      rw [lintegral_indicator measurableSet_Iic, setLIntegral_const,
        Measure.restrict_apply measurableSet_Iic, inter_comm, show Ioi 0 ∩ Iic a = Ioc _ _ from rfl,
        Real.volume_Ioc, sub_zero, one_mul]

lemma wildMeasure_lt_top {S : Set W} (hS : MeasurableSet S)
    (he : ∀ᶠ r in atTop, Disjoint S (ram (W := W) r : Set W)) :
    wildMeasure W S < ∞ := by
  obtain ⟨a,h⟩ := eventually_atTop.mp he
  exact (wildMeasure_le W hS (fun r hr => h r hr.le)).trans_lt ENNReal.ofReal_lt_top

end UpperRam
end OAI.NumberTheory.Langlands
