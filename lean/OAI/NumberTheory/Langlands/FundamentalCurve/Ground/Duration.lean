module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.RawGeometry
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Below
import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Sequence

/-! Approximation, continuity and semicontinuity for durations. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ground

open Filter Topology _root_.MeasureTheory
open scoped ENNReal

variable {G : Ground} [G.LambdaRules] {x y : G.Z} {a : Pattern G.Z}
variable {F : ℕ → Pattern G.Z}

theorem duration_below {χ : G.Pt} {v : ℝ≥0∞} (h : Continuous a.height)
    {Q : (G.Z → ℝ) → Prop} (B : Pattern.CanBlend Q) (hv : v < G.duration a χ) :
    ∃ b : Pattern G.Z, b.IsCutoff ∧ Q b.height ∧ b.Margin a ∧ 1 ∉ b.carrier ∧
      v < G.duration b χ := by
  have hae : ∀ᵐ d ∂G.contact χ, d ∈ ({1} : Set G.Z)ᶜ := by
    simpa [ae_iff] using LambdaRules.zero χ
  obtain ⟨b, c, q, m, k, l⟩ := B.exists_below_lintegral h
    isClosed_singleton.isOpen_compl hae hv
  exact ⟨_, c, q, m, (fun hx => k hx rfl), l⟩

theorem tendsto_duration (out : 1 ∉ a.carrier) (h : a.Tightens F) (χ) :
    Tendsto (fun n => G.duration (F n) χ) atTop (𝓝 (G.duration a χ)) := by
  obtain ⟨m, hm⟩ := (h.eventually_notMem out).exists
  apply tendsto_lintegral_filter_of_dominated_convergence _
    (Eventually.of_forall fun n => (F n).measurable.ennreal_ofReal)
    _ (duration_finite _ hm χ) (Eventually.of_forall fun x => ENNReal.tendsto_ofReal (h.tendsto x))
  filter_upwards [eventually_ge_atTop m] with n hn
  exact Eventually.of_forall fun x => ENNReal.ofReal_le_ofReal ((h.antitone hn).2 x)

theorem tendsto_D (out : x / y ∉ a.carrier) (h : a.Tightens F) (χ) :
    Tendsto (fun n => G.D (F n) x y χ) atTop (𝓝 (G.D a x y χ)) := by
  simp only [D_eq]
  exact tendsto_duration (by simpa) (h.shift x y) χ

variable [G.Vague]

theorem lower_duration (h : Continuous a.height) :
    LowerSemicontinuous (G.duration a) := by
  intro χ v hv
  obtain ⟨b, c, -, m, out, k⟩ := duration_below h Pattern.canBlend_true hv
  exact ((Vague.duration c.continuous out).lowerSemicontinuous χ v k).mono fun _ l =>
    l.trans_le (duration_mono m.le.2 _)

omit [G.LambdaRules] [G.Vague] in
theorem continuous_shift (x y) (h : Continuous a.height) :
    Continuous (a.shift x y).height :=
  continuous_const.mul (h.comp (Pattern.shiftTwist x y).base.continuous)

omit [G.LambdaRules] in
theorem continuous_D (out : x / y ∉ a.carrier) (h : Continuous a.height) :
    Continuous (G.D a x y) := by
  rw [D_eq]
  exact Vague.duration (continuous_shift _ _ h) (by simpa)

theorem lower_D (x y) (h : Continuous a.height) :
    LowerSemicontinuous (G.D a x y) := by
  rw [D_eq]
  exact lower_duration (continuous_shift _ _ h)

theorem upper_D (out : x / y ∉ a.carrier) :
    UpperSemicontinuous (G.D a x y) := by
  obtain ⟨F, h⟩ := a.exists_tightens
  intro χ v hv
  obtain ⟨n, k, l⟩ := ((h.eventually_notMem out).and
    ((tendsto_D out h χ).eventually (gt_mem_nhds hv))).exists
  have c := continuous_D k (h.envelope n).cutoff.continuous
  exact (c.upperSemicontinuous χ v l).mono fun ψ w =>
    (D_mono (h.envelope n).le.2 x y ψ).trans_lt w

theorem upper_toReal_D (out : x / y ∉ a.carrier) :
    UpperSemicontinuous (fun χ => (G.D a x y χ).toReal) := by
  intro χ v hv
  have e (ψ) : G.D a x y ψ < ENNReal.ofReal v ↔ (G.D a x y ψ).toReal < v :=
    ENNReal.lt_ofReal_iff_toReal_lt (D_finite _ out ψ)
  exact (upper_D out χ _ ((e χ).mpr hv)).mono fun ψ w => (e ψ).mp w

end OAI.NumberTheory.Langlands.FundamentalCurve.Ground
