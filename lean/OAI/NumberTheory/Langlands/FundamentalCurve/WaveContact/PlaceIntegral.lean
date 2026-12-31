module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveContact.Wave
public import OAI.NumberTheory.Langlands.PlacePt.ContactMeasurable

/-! The wave-contact law as an integral over compact-place points. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WaveContact

open _root_.MeasureTheory
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] [Wave K] [WaveContact K]

lemma lambda_lintegral {f : TimeGroup K → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂TimeGroup.lambda (Wave.omega K) =
      ∫⁻ x, ∫⁻ z, f z ∂x.contact ∂placeMeasure K := by
  rw [lambda_eq_sum, placeMeasure, lintegral_sum_measure, lintegral_sum_measure]
  exact tsum_congr fun v => PlacePt.lintegral_contactAt v hf

lemma lambda_apply {s : Set (TimeGroup K)} (hs : MeasurableSet s) :
    TimeGroup.lambda (Wave.omega K) s = ∫⁻ x, x.contact s ∂placeMeasure K := by
  rw [← lintegral_indicator_one hs, lambda_lintegral (f := s.indicator 1) (measurable_const.indicator hs)]
  simp_rw [lintegral_indicator_one hs]

end OAI.NumberTheory.Langlands.FundamentalCurve.WaveContact
