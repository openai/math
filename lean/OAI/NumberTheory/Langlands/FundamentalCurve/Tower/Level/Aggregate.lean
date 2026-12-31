module

public import OAI.MeasureTheory.Langlands.BindOrZero
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Measurable
public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveHave
import OAI.NumberTheory.Langlands.PlacePt.ContactMeasurable
import OAI.NumberTheory.Langlands.OrbitsPlaceLabel

/-! Total of average contacts at any level. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open MeasureTheory.Langlands

open _root_.MeasureTheory Set
open scoped ENNReal

section
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (L : T.Level)

/-- Total of average contacts. -/
def contactSum : Measure L.Z :=
  Measure.sum fun v => bindOrZero (L.compactLaw v) L.contact

variable [SecondCountableTopology L.K] [L.CompactLaws] [L.ContactLaws]

theorem lintegral_contactSum {f : L.Z → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂L.contactSum =
    ∑' v, ∫⁻ x, ∫⁻ z, f z ∂L.contact x ∂L.compactLaw v := by
  rw [contactSum, lintegral_sum_measure]
  refine tsum_congr fun _ ↦ ?_
  rw [bindOrZero_eq_bind L.measurable_contact.aemeasurable]
  exact Measure.lintegral_bind L.measurable_contact.aemeasurable hf.aemeasurable

theorem lintegral_contactSum_eval {f : L.Z → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂L.contactSum =
    ∑' v, ∫⁻ e, ∫⁻ z, f z ∂L.contact (L.compactPt v e) ∂(B.compact v).law := by
  rw [L.lintegral_contactSum hf]
  refine tsum_congr fun v => ?_
  rw [compactLaw_eq_map, lintegral_map (L.measurable_lintegral_contact hf)
    (L.continuous_compactPt v).measurable]

theorem contactSum_apply {s} (hs : MeasurableSet s) :
    L.contactSum s = ∑' v, ∫⁻ x, L.contact x s ∂L.compactLaw v := by
  simpa only [lintegral_indicator_one hs] using
    L.lintegral_contactSum (f := s.indicator 1) (measurable_const.indicator hs)

theorem contactSum_apply_eval {s} (hs : MeasurableSet s) :
    L.contactSum s = ∑' v, ∫⁻ e, L.contact (L.compactPt v e) s ∂(B.compact v).law := by
  simpa only [lintegral_indicator_one hs] using
    L.lintegral_contactSum_eval (f := s.indicator 1) (measurable_const.indicator hs)

theorem contactSum_one : L.contactSum {1} = 0 := by
  rw [contactSum_apply _ (measurableSet_singleton _)]
  simp [show ∀ x, L.contact x {1} = 0 from fun x => x.good_contact.finite.zero]

end

variable {B : Base} [B.Valid] {T : Tower B} [T.Valid]

section
variable [HaveLevelContact]

theorem contactSum_map {L M : T.Level} (h : L ≤ M) :
    L.contactSum = mapOffOne (TimeGroup.map (projOfLE h)) M.contactSum := by
  have hm : Measurable (TimeGroup.map (projOfLE h)) := (TimeGroup.map (projOfLE h)).continuous.measurable
  refine ext_offOne ((L.contactSum_one).trans (mapOffOne_one ..).symm) fun s hs hn => ?_
  rw [mapOffOne_apply hm hs hn, L.contactSum_apply_eval hs, M.contactSum_apply_eval (hm hs)]
  simp_rw [contact_map h, mapOffOne_apply hm hs hn]

variable (T)

theorem contactSum_full :
    (full : T.Level).contactSum = Measure.sum (contactAt T.K) := by
  ext s hs
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs]
  have hf : Measurable (s.indicator (1 : T.Z → ℝ≥0∞)) := measurable_const.indicator hs
  rw [(full : T.Level).lintegral_contactSum hf, lintegral_sum_measure]
  refine (Place.ratEquiv.tsum_eq _).symm.trans (tsum_congr fun v => ?_)
  rw [← T.placeProb_eq_compactLaw]
  exact (PlacePt.lintegral_contactAt (K := T.K) v hf).symm

end

theorem lambda_eq_contactSum [HaveContact] [HaveWave] (L : T.Level) :
    TimeGroup.lambda (Wave.omega L.K) = L.contactSum := by
  rw [contactSum_map L.le_full, contactSum_full, ← WaveContact.lambda_eq_sum]
  exact L.push.lambda_eq.symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
