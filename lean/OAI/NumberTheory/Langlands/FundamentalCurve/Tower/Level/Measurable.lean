module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactHave
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactBasic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Metrizable.Urysohn

/-! Measurability of level contacts. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open _root_.MeasureTheory Set
open scoped ENNReal

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (L : T.Level)
    [SecondCountableTopology L.K] [L.CompactLaws]

theorem measurable_of_orbit {Y : Type*} [MeasurableSpace Y] {f : L.CompactPt → Y}
    (h : ∀ x, Measurable (fun z : L.Z => f (z • x))) : Measurable f := by
  intro s hs
  have hu : (⋃ v, {x : L.CompactPt | x.label = v}) = univ :=
    eq_univ_of_forall (fun x => mem_iUnion.mpr ⟨_,rfl⟩)
  rw [← inter_univ (f ⁻¹' s), ← hu, inter_iUnion]
  refine MeasurableSet.iUnion fun v => ?_
  obtain ⟨x,rfl⟩ := CompactPt.label_surjective (L := L) v
  have ho : Measurable (fun z : L.Z => z • x) := by fun_prop
  have : PolishSpace (Multiplicative ℝ) := inferInstanceAs (PolishSpace ℝ)
  have : PolishSpace L.K := by
    let := TopologicalSpace.metrizableSpaceMetric L.K
    infer_instance
  rw [← x.orbit_eq, MulAction.orbit, ← ho.measurableSet_preimage_iff_inter_range
      x.isOpen_orbit.measurableSet]
  exact h x hs

variable [L.ContactLaws]

instance (x : L.CompactPt) : SigmaFinite (L.contact x) :=
  x.good_contact.finite.sigmaFinite

theorem measurable_lintegral_contact {f : L.Z → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun x => ∫⁻ z, f z ∂L.contact x) := by
  apply L.measurable_of_orbit
  intro x
  have hc (z : L.Z) : Measurable (fun y => z*y*z⁻¹) := by fun_prop
  simp_rw [x.contact_smul, lintegral_map hf (hc _)]
  exact Measurable.lintegral_prod_right
    (hf.comp (show Measurable (fun p : L.Z × L.Z => p.1*p.2*p.1⁻¹) by fun_prop))

theorem measurable_contact_apply {s} (hs : MeasurableSet s) :
    Measurable (fun x => L.contact x s) := by
  simp_rw [← lintegral_indicator_one hs]
  exact L.measurable_lintegral_contact (measurable_const.indicator hs)

theorem measurable_contact : Measurable L.contact :=
  Measure.measurable_of_measurable_coe _ fun _ => L.measurable_contact_apply

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
