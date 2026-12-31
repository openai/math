module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reg.ArchMass
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reg.Cutoff
import OAI.NumberTheory.Langlands.ArchReal
import OAI.NumberTheory.Langlands.ArchBasic
import OAI.NumberTheory.Langlands.ArchMeasure

/-! # Archimedean calibration and cutoff -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reg

open Langlands

open Filter _root_.MeasureTheory _root_.NumberField Set _root_.Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

private def absTime (z : TimeGroup K) := |z.1.toAdd|

private lemma meas {G : Type} [MeasurableSpace G] : Measurable (absTime (K := G)) := by
  unfold absTime
  fun_prop

variable {x : PlacePt K} {p : InfinitePlace ℚ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma via_mass (h : ArchMass K) (hp : x.rational = p.toPlace) {f : ℝ → E}
    (hm : StronglyMeasurable f)
    (hi : IntegrableOn (fun t => archDensity (1/2) t • f t) (Ioi 0)) :
    Integrable (f ∘ absTime) x.symContact ∧
    (∫ z, f (absTime z) ∂x.symContact) =
      (2 : ℝ) • ∫ t in Ioi (0 : ℝ), archDensity (1/2) t • f t := by
  have e : x.symContact.map absTime = _ := h x p hp
  constructor
  · rw [← integrable_map_measure hm.aestronglyMeasurable meas.aemeasurable, e]
    exact (integrable_archMeasure_iff.mpr hi).smul_measure (by simp)
  · rw [← integral_map meas.aemeasurable hm.aestronglyMeasurable, e, integral_smul_measure,
      integral_archMeasure, ENNReal.toReal_ofNat]

lemma reg_even_arch (hm : ArchMass K) (hp : x.rational = p.toPlace)
    {h : ℝ → ℂ} (he : ∀ t, h (-t) = h t) (hc : Continuous h) (hs : HasCompactSupport h)
    {C : ℝ} (hl : ∀ t, ‖h t - h 0‖ ≤ C * |t|) :
    Integrable (regSub x.rational (fun z => h z.1.toAdd)) x.symContact ∧
      x.reg (fun z => h z.1.toAdd) = 2 * archDist 0 h := by
  let f t := h t - Real.exp (-t / 2) • h 0
  have e (t) : archDensity (1/2) t • f t = archIntegrand 0 h t := by
    unfold archDensity archIntegrand
    simp only [f, Complex.real_smul, add_zero]
    push_cast
    rw [show Complex.exp (-↑t) =
      Complex.exp (-(1/2) * t) * Complex.exp (-↑t / 2) by rw [← Complex.exp_add]; congr 1; ring]
    ring
  obtain ⟨hi, eqn⟩ := via_mass (f := f) hm hp
    (Continuous.stronglyMeasurable (by fun_prop))
    (by simp_rw [e]; exact archIntegrable_of_compact 0 hc.measurable hs hl)
  rw [PlacePt.reg, hp,
    show regSub p.toPlace (fun z : TimeGroup K => h z.1.toAdd) = fun z => f (absTime z) from by
      funext z; simp only [regSub, regCut, f, absTime]; cases le_total z.1.toAdd 0 with
      | inl h => rw [abs_of_nonpos h, he]; rfl
      | inr h => rw [abs_of_nonneg h]; rfl, eqn]
  refine ⟨hi, ?_⟩
  simp_rw [e, regCoeff, Complex.real_smul]
  have g : ((digammaℝ 1).re : ℂ) = digammaℝ 1 := by simpa using ofReal_re_digammaℝ 1
  simp [g, archDist]; ring

private lemma cut_mass (hm : ArchMass K) (hp : x.rational = p.toPlace) {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun z => Real.exp (-absTime z / 2)) {z | δ < absTime z} x.symContact ∧
    (∫ z in {z | δ < absTime z}, Real.exp (-absTime z / 2) ∂x.symContact) =
      2 * ∫ t in Ioi δ, archDensity 1 t := by
  let f := (Ioi δ).indicator (fun t => Real.exp (-t / 2))
  have e : (fun t => archDensity (1/2) t • f t) = (Ioi δ).indicator (archDensity 1) := by
    funext t
    by_cases ht : t ∈ Ioi δ
    · simp only [f, indicator_of_mem ht, smul_eq_mul, archDensity]
      rw [div_mul_eq_mul_div, ← Real.exp_add]
      ring_nf
    · simp [f, ht]
  obtain ⟨hi, eqn⟩ := via_mass (f := f) hm hp
    ((Continuous.stronglyMeasurable (by fun_prop)).indicator measurableSet_Ioi) (by
      rw [e, integrableOn_indicator_iff measurableSet_Ioi]
      exact (integrable_archDensity_Ioi (by norm_num) hδ).mono_set inter_subset_left)
  have hs : MeasurableSet {z : TimeGroup K | δ < absTime z} := measurableSet_Ioi.preimage meas
  rw [e, setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right hδ.le] at eqn
  rw [← integrable_indicator_iff hs, ← integral_indicator hs]
  exact ⟨hi,eqn⟩

lemma tendsto_reg (hm : ArchMass K) (hp : x.rational = p.toPlace)
    [CompleteSpace E] {f : TimeGroup K → E}
    (hi : Integrable (regSub x.rational f) x.symContact) :
    Tendsto (fun δ : ℝ => (∫ z in {z | δ < |z.1.toAdd|}, f z ∂x.symContact)
      - (2 * ((digammaℝ 1).re + ∫ t in Ioi δ, archDensity 1 t)) • f 1)
      (𝓝[>] 0) (𝓝 (x.reg f)) := by
  let g := regSub x.rational f
  let S δ := {z : TimeGroup K | δ < absTime z}
  have hs δ : MeasurableSet (S δ) := measurableSet_Ioi.preimage meas
  have hae : ∀ᵐ z ∂x.symContact, 0 < absTime z := by
    rw [← ae_map_iff meas.aemeasurable measurableSet_Ioi,
      show x.symContact.map absTime = _ from hm x p hp]
    rw [ae_iff, Measure.smul_apply, ae_iff.mp (archMeasure_ae_pos _), smul_zero]
  have ht : Tendsto (fun δ => ∫ z, (S δ).indicator g z ∂x.symContact) (𝓝[>] 0)
      (𝓝 (∫ z, g z ∂x.symContact)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun z => ‖g z‖)
    · exact Eventually.of_forall fun δ => hi.aestronglyMeasurable.indicator (hs δ)
    · exact Eventually.of_forall fun δ => Eventually.of_forall fun z => norm_indicator_le_norm_self _ _
    · exact hi.norm
    · filter_upwards [hae] with z hz
      apply tendsto_const_nhds.congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hz)] with δ hδ
      exact (indicator_of_mem (show z ∈ S δ from hδ) g).symm
  refine (ht.const_add (regCoeff x.rational • f 1)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  obtain ⟨hc,eqn⟩ := cut_mass hm hp (show 0 < δ from hδ)
  have e : (∫ z in S δ, f z ∂x.symContact) =
      ∫ z in S δ, g z + Real.exp (-absTime z / 2) • f 1 ∂x.symContact := by
    congr 1
    funext z
    simp [g, regSub, hp, regCut, absTime]
  change _ = (∫ z in S δ, f z ∂x.symContact) - _
  rw [e, integral_add (f := g) hi.restrict (hc.integrable.smul_const (f 1)),
    integral_smul_const, eqn, integral_indicator (hs δ), hp, regCoeff]
  rw [mul_add, add_smul, neg_mul, neg_smul]
  abel

lemma ofReal_cutoffConst (δ : ℝ) :
    ((2 * ((digammaℝ 1).re + ∫ t in Ioi δ, archDensity 1 t) : ℝ) : ℂ) = cutoffConst δ := by
  have g : ((digammaℝ 1).re : ℂ) = digammaℝ 1 := by simpa using ofReal_re_digammaℝ 1
  simp [g, cutoffConst]

end OAI.NumberTheory.Langlands.FundamentalCurve.Reg
