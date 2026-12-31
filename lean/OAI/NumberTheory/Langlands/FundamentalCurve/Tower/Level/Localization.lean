module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Aggregate
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactPt.CompactHigh

/-!
# Theorem 20.3.8 (also vague continuity, time marginal, high limit)

A combined statement at any (straight Lie or full) tower level.
Further assertions: `ContactHave` (`HaveContact`, includes projection),
`HaveContactPersistence.ContactPersistence` (`HaveContactPersistence`).
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open _root_.MeasureTheory Set _root_.Topology Contact _root_.Filter TimeGroup

section
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (L : T.Level)

/-- Vague continuity away from 1. -/
theorem continuous_integral_contact
    [SecondCountableTopology L.K] [L.CompactLaws] [L.ContactLaws]
    {f : L.Z → ℝ} (hf : Continuous f) (hk : HasCompactSupport f) (h1 : 1 ∉ tsupport f) :
    Continuous (fun x => ∫ z, f z ∂L.contact x) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  unfold ContinuousAt
  rw [← one_smul L.Z x]
  refine Tendsto.mono_left ?_ (x.isOpenMap_orbit.nhds_le 1)
  rw [tendsto_map'_iff, Function.comp_def]
  change ContinuousAt (fun u : L.Z => ∫ z, f z ∂L.contact (u • x)) 1
  have h (u : L.Z) : ∫ z, f z ∂L.contact (u • x) = ∫ z, f (u*z*u⁻¹) ∂L.contact x := by
    rw [x.contact_smul, integral_map (by fun_prop) hf.aestronglyMeasurable]
  simp_rw [h]
  obtain ⟨K,hK,hK1⟩ := exists_compact_mem_nhds (1 : L.Z)
  let S := (fun p : L.Z × L.Z => p.1⁻¹ * p.2 * p.1) '' (K ×ˢ tsupport f)
  have hs : IsCompact S := (hK.prod hk).image (by fun_prop)
  have hs1 : 1 ∉ S := by
    rintro ⟨⟨u,z⟩,⟨-,hz⟩,e⟩
    change u⁻¹ * z * u = 1 at e
    have : z = 1 := by simpa [← mul_assoc] using congrArg (fun y => u*y*u⁻¹) e
    exact h1 (this ▸ hz)
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hf
  refine continuousAt_of_dominated (bound := S.indicator (fun _ => C))
    (.of_forall fun u => by fun_prop) ?_ ?_ (.of_forall fun z => by fun_prop)
  · filter_upwards [hK1] with u hu using .of_forall fun z => by
      by_cases hz : z ∈ S
      · rw [indicator_of_mem hz]; exact hC _
      · rw [indicator_of_notMem hz, image_eq_zero_of_notMem_tsupport (f := f), norm_zero]
        exact fun hh => hz ⟨⟨u,_⟩, ⟨hu,hh⟩, by simp [← mul_assoc]⟩
  · exact (integrableOn_const (x.good_contact.finite.lt_top hs hs1).ne).integrable_indicator
      hs.measurableSet

structure Localization : Prop where
  contact (x : L.CompactPt) :
    GoodContact (MulAction.stabilizer L.Z x) (L.contact x)
  equivariance (x : L.CompactPt) (z : L.Z) :
    L.contact (z • x) = (L.contact x).map (fun y => z * y * z⁻¹)
  vague {f : L.Z → ℝ} :
    Continuous f → HasCompactSupport f → 1 ∉ tsupport f →
    Continuous (fun x => ∫ z, f z ∂L.contact x)
  sum (s) (hs : MeasurableSet s) :
    lambda (Wave.omega L.K) s =
      ∑' v, ∫⁻ x, L.contact x s ∂L.compactLaw v
  -- positive time marginal
  marginal (x : L.CompactPt) :
    ((L.contact x).map (fun z => z.1.toAdd)).restrict (Ioi 0) =
    positiveMarginal (Place.ratEquiv.symm x.label).period
  -- high translation, (20.8); right suffices by conjugation
  translate (x : L.CompactPt) {f : L.Z → ℝ} :
    Continuous f → HasCompactSupport f →
    Tendsto (fun d : stab L.K x => ∫ z, f (z * (d : L.Z)⁻¹) ∂L.contact x)
      (highTime _) (𝓝 (∫ z : stab L.K x, f z ∂beta _))

end

theorem localization_of_have
    [HaveWave] [HaveContact] {B : Base} [B.Valid] {T : Tower B} [T.Valid] (L : T.Level) :
    L.Localization where
  contact x := x.good_contact
  equivariance x := x.contact_smul
  vague := L.continuous_integral_contact
  sum _ hs := by rw [L.lambda_eq_contactSum, L.contactSum_apply hs]
  marginal x := x.marginal_contact
  translate x := x.high_contact.tendsto_right

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
