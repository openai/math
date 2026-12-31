module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Spacing
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Swell

/-!
# Bleaching via the scalar gap
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Reading Score ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


namespace Corona

open Analysis.Langlands

variable (s : Corona L) {F G : Score L}


lemma q_sum (hf : Fine F) {T} (hb : Banded F T) :
    s.q F = ∑ i ∈ T, (∫ t, ‖mark (i,t) F‖ ^ 2 ∂s.M i) / (4*π) := by
  rw [q,s.pair_sum F hf hb]
  have e i t : waveNote F F i t = ((‖mark (i,t) F‖ ^ 2 : ℝ) : ℂ) := by
    simp [waveNote,inner_self_eq_norm_sq_to_K]
  simp only [listen,e,integral_complex_ofReal,Complex.ofReal_re]

variable {u : Pulse}

lemma q_white (hu : Smooth u) :
    s.q (chord u Mode.scalar.e) = (∫ t, ‖angFT u t‖^2 ∂s.M .scalar) / (4*π) := by
  have h := Band.single (Mode.scalar (L := L)).facet_e
  rw [s.q_sum (Fine.chord h.trig hu) (h.chord u), Finset.sum_singleton]
  simp [mark_chord,norm_smul,mul_pow,Mode.peak]

lemma gap : ∃ d : ℝ, 0 < d ∧ ∀ᵐ t ∂s.M .scalar, d ≤ |t| := by
  obtain ⟨d,hd,h⟩ := Metric.isOpen_iff.mp Measure.isClosed_support.isOpen_compl _ s.scalar.gap
  exact ⟨d,hd,(show ∀ᵐ t ∂s.M .scalar, t ∈ (s.M .scalar).support from
    Measure.support_mem_ae).mono fun t ht => not_lt.mp fun e =>
      h (show t ∈ Metric.ball 0 d by simpa) ht⟩

lemma bleach (hu : Smooth u) :
    Tendsto (fun R => s.q (chord (swell u R) Mode.scalar.e)) atTop (𝓝 0) := by
  obtain ⟨d,hd,h⟩ := s.gap
  obtain ⟨g,hg,hg'⟩ := swell_off hu hd
  obtain ⟨f,hf,hf'⟩ := hg.dominator (μ := s.M .scalar)
  refine squeeze_zero' (Eventually.of_forall fun _ => s.q_pos _) ?_
    (tendsto_const_nhds.div_atTop tendsto_id : Tendsto
      (fun R : ℝ => ((∫ t, f t ∂s.M .scalar)/(4*π))/R) atTop _)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
  rw [le_div_iff₀' (by linarith), s.q_white (hu.swell _),
    ← mul_div_assoc, ← integral_const_mul]
  exact div_le_div_of_nonneg_right (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => mul_nonneg (by linarith) (sq_nonneg _)) hf
    (h.mono fun t ht => (hg' t ht _ hR).trans (hf' t))) (by positivity)

lemma majorant (hf : Sunny F) {ε} (hε : 0 < ε) :
    ∃ H, Fine H ∧ Sunny (H-F) ∧ s.q H < ε := by
  obtain ⟨u,hu,hu0,h1,-⟩ := hill (a := 1) (b := 2) zero_lt_one (by norm_num)
  obtain ⟨a,ha⟩ := low F
  obtain ⟨c,hc⟩ := F.signal.bdd
  have hc0 := (norm_nonneg _).trans (hc 1)
  obtain ⟨R,hq,hRa,hR⟩ := (((s.bleach (hu.smul c)).eventually (gt_mem_nhds hε)).and
    ((eventually_ge_atTop a).and (eventually_gt_atTop 0))).exists
  refine ⟨_, Fine.chord (Trig.single Mode.scalar.facet_e) ((hu.smul c).swell R), ?_, hq⟩
  intro p
  rw [Reading.coe_sub, Pi.sub_apply, sub_nonneg, chord_apply,
    show (Mode.scalar.e p.2) = 1 from rfl,mul_one]
  by_cases hp : F p = 0
  · rw [hp]
    exact ((hu0.smul hc0).swell R) _
  simp only [swell_coe hR, Reading.coe_real_smul, Pi.smul_apply]
  rw [h1]
  · rw [←hf.lift, ← hf.norm_val, Complex.real_smul,mul_one]
    exact ⟨hc p,rfl⟩
  · rw [abs_mul, abs_of_pos (inv_pos.mpr hR),inv_mul_le_iff₀ hR,mul_one]
    exact (abs_le.mpr (ha p hp)).trans hRa

end Corona

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
