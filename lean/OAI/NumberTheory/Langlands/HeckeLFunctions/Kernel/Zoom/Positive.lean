module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Zoom.Rate
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Conclusion
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.NuclearRule
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Continuity
import OAI.NumberTheory.Langlands.Clarifications
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Basic
import OAI.NumberTheory.Langlands.MotionContact
import OAI.NumberTheory.Langlands.PlacePt.PointTopology

/-!
# Approximation and positivity (nuc:positive)

Paper 3 §26
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Zoom

/-! ## Approximation off the identity (nuc:positive) -/

section

open TimeGroup FundamentalCurve Nuc CompactlySupported _root_.Filter _root_.Topology
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable [Wave K] {H : Harmonic K}

/-- Approximation off the identity, in a fixed box. -/
theorem dense (p : Conclusion H) (h : Cutoff H)
    (b : nuclearGraphs H) (hz : b.val 1 = 0) :
    ∃ T : ℝ, ∀ δ : ℝ≥0∞, 0 < δ → ∃ c : C_c(TimeGroup K, ℂ),
      CylTest c ∧ Box T c ∧ 1 ∉ tsupport c ∧ weightedGauge K (⇑b.val - ⇑c) < δ := by
  obtain ⟨u,tu,uz⟩ := exists_smooth_value (K := K) 1
  let W := weightedGauge K
  have fu : W u < ⊤ := (p.price.criterion.compare.lt_top (test_cc _)).mpr
    (p.price.average.traceClass tu)
  obtain ⟨T,bt⟩ := (test_cc b.val).box
  obtain ⟨U,bu⟩ := (test_cc u).box
  refine ⟨max (T+1) U, fun δ hd => ?_⟩
  have ht : Tendsto (fun x : ℝ≥0∞ => x + (x * W u) + x) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun x : ℝ≥0∞ => x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (hi.add (ENNReal.Tendsto.mul_const hi (Or.inr fu.ne))).add hi
  obtain ⟨ε,hε,e⟩ := ((show ∀ᶠ x : ℝ≥0∞ in 𝓝[>] 0, 0 < x from
    self_mem_nhdsWithin).and (ht.eventually (gt_mem_nhds hd))).exists
  obtain ⟨g,bg,ng⟩ := p.dense_graph b bt hε
  let c := g.val - (g.val 1) • u
  have tg : CylTest g.val := g.property
  have tc : CylTest c := tg.sub (tu.const_smul _)
  have cz : c 1 = 0 := by simp [c,uz]
  have bc : Box (max (T+1) U) c :=
    (bg.mono (le_max_left ..)).sub ((bu.mono (le_max_right ..)).smul _)
  obtain ⟨a,ta,_,ka,-⟩ := h c tc cz
  obtain ⟨r,kr⟩ := ((ka W p.price).tendsto.eventually (gt_mem_nhds hε)).exists
  refine ⟨a r,(ta r).1,?_, (ta r).2.1,?_⟩
  · intro z hz'
    exact not_not.mp (fun he => ((ta r).2.2 he) (bc z hz'))
  apply lt_of_le_of_lt _ e
  rw [← sub_add_sub_cancel (⇑b.val) c (a r)]
  refine (p.fourier.add ((test_cc _).sub (test_cc _)) ((test_cc _).sub (test_cc _))).trans
    (add_le_add ?_ kr.le)
  change W (⇑b.val - (⇑g.val - g.val 1 • ⇑u)) ≤ ε + ε * W u
  rw [sub_sub_eq_add_sub, add_sub_right_comm]
  refine (p.fourier.add ((test_cc _).sub (test_cc _)) ((test_cc _).smul _)).trans
    (add_le_add ng.le ?_)
  rw [p.fourier.smul (test_cc _)]
  apply mul_le_mul_left
  have := (p.price.criterion.eval ((test_cc b.val).sub (test_cc g.val)) 1).trans ng.le
  simpa [hz] using this

end

/-! ## Lower semicontinuous diagonal representative -/

section

open _root_.Filter _root_.MeasureTheory
open scoped _root_.Topology ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

private lemma lsc {f : TimeGroup K → ℝ≥0∞} (c : Continuous f) :
    LowerSemicontinuous (fun x : PlacePt K => ∫⁻ z, f z ∂x.contact) := by
  rw [lowerSemicontinuous_iff]
  intro x
  rw [lowerSemicontinuousAt_iff_le_liminf]
  have e : (𝓝 (1 : TimeGroup K)).map (fun a => a • x) = 𝓝 x := by
    rw [x.isOpenMap_orbit.map_nhds_eq (by fun_prop), one_smul]
  rw [← e, liminf, Filter.map_map, ← liminf, Function.comp_def]
  let g := fun (a z : TimeGroup K) => f (a*z*a⁻¹)
  have ig : (fun a : TimeGroup K => ∫⁻ z, f z ∂(a • x).contact) =
      (fun a => ∫⁻ z, g a z ∂x.contact) := by
    funext a
    rw [PlacePt.contact_smul, lintegral_map c.measurable (by fun_prop)]
  rw [ig]
  refine le_trans ?_ (lintegral_liminf_le fun a => (c.comp (by fun_prop)).measurable)
  refine lintegral_mono fun z => ?_
  have cg : Continuous (fun a => g a z) := c.comp (by fun_prop)
  simpa [g] using (cg.tendsto 1).liminf_eq.ge

def positivePart (b : TimeGroup K → ℂ) (x : PlacePt K) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (b z).re ∂x.contact

variable {H : Harmonic K}

theorem positive_diagonal (p : Paid H) (b : nuclearGraphs H)
    (hz : b.val 1 = 0)
    (h : ∀ z, 0 ≤ (b.val z).re ∧ (b.val z).im = 0) :
    LowerSemicontinuous (positivePart b.val) ∧
      ∀ᵐ x ∂placeMeasure K, positivePart b.val x ≠ ⊤ ∧
        ((positivePart b.val x).toReal : ℂ) = p.collapse b x := by
  constructor
  · exact lsc (ENNReal.continuous_ofReal.comp (Complex.continuous_re.comp b.val.continuous))
  filter_upwards [p.ae b.property, p.collapse_ae b] with x ok eqn
  have i := (regular_vanish hz).mp ok.regular
  let f := fun z => (b.val z).re
  have nn : ∀ z, 0 ≤ f z := fun z => (h z).1
  have hp : positivePart b.val x = ENNReal.ofReal (∫ z, f z ∂x.contact) :=
    (ofReal_integral_eq_lintegral_ofReal i.re (ae_of_all _ nn)).symm
  rw [eqn, hp, bar_vanish x hz]
  refine ⟨by simp, ?_⟩
  rw [ENNReal.toReal_ofReal (integral_nonneg nn), ← integral_complex_ofReal]
  exact integral_congr_ae (ae_of_all _ fun z => Complex.ext rfl (by simp [(h z).2]))

end

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Zoom
