module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Measure

/-! Approximate continuous heights from below away from a nullset. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pattern

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- Prescribe the given heights only on a compact set. -/
def onCompact (a : Pattern X) {s : Set X} (h : IsCompact s) : Pattern X where
  carrier := s
  height := s.indicator a.height
  isCompact := h
  nonneg := indicator_nonneg (fun x _ => a.nonneg x)
  upper := by
    intro x b hb
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx] at hb
      exact (a.upper x b hb).mono fun _ hy =>
        (indicator_le_self' (fun _ _ => a.nonneg _) _).trans_lt hy
    · rw [indicator_of_notMem hx] at hb
      filter_upwards [h.isClosed.isOpen_compl.mem_nhds hx] with y hy
      rwa [indicator_of_notMem hy]
  support_subset := support_indicator_subset

@[simp] theorem onCompact_carrier (a : Pattern X) {s : Set X} (h : IsCompact s) :
    (a.onCompact h).carrier = s := rfl

theorem onCompact_apply (a : Pattern X) {s : Set X} (h : IsCompact s) (x : X) :
    a.onCompact h x = s.indicator a.height x := rfl

namespace CanBlend

variable {a : Pattern X} {s : Set X} {Q : (X → ℝ) → Prop}

theorem exists_below_compact (B : CanBlend Q) (h : Continuous a.height)
    (hs : IsOpen s) {K : Set X} (hK : IsCompact K) (hKs : K ⊆ s ∩ {x | 0 < a x})
    {r : ℝ≥0} (hr : r < 1) :
    ∃ F : Pattern X, F.IsCutoff ∧ Q F.height ∧ F.Margin a ∧ F.carrier ⊆ s ∧
      ∀ x ∈ K, r * a x < F x := by
  let b := r • a.onCompact hK
  have hb : b.Margin a := by
    intro x hx
    change x ∈ K at hx
    simp only [b, smul_apply, onCompact_apply, indicator_of_mem hx]
    exact mul_lt_of_lt_one_left (hKs hx).2 hr
  have hn : {p : X × ℝ | p.2 < a p.1} ∩ (Prod.fst ⁻¹' s) ∈ 𝓝ˢ b.hypo :=
    ((isOpen_lt continuous_snd (h.comp continuous_fst)).inter
      (hs.preimage continuous_fst)).mem_nhdsSet.mpr
        (fun _ hx => ⟨margin_iff_hypo.mp hb hx, (hKs hx.1).1⟩)
  obtain ⟨F, e, q, k⟩ := B.exists_envelope_hypo hn
  refine ⟨F, e.cutoff, q, margin_iff_hypo.mpr (k.trans inter_subset_left),
    fun _ hx => (k (mem_hypo hx)).2, fun x hx => ?_⟩
  simpa [b, onCompact_apply, hx] using e.margin x hx

variable [LocallyCompactSpace X] [SecondCountableTopology X]

theorem exists_below_seq (B : CanBlend Q) (h : Continuous a.height) (hs : IsOpen s) :
    ∃ F : ℕ → Pattern X,
      (∀ n, (F n).IsCutoff ∧ Q (F n).height ∧ (F n).Margin a ∧ (F n).carrier ⊆ s) ∧
      ∀ x ∈ s, Tendsto (fun n => F n x) atTop (𝓝 (a x)) := by
  let u := s ∩ {x | 0 < a x}
  have : LocallyCompactSpace u :=
    (hs.inter (isOpen_lt continuous_const h)).locallyCompactSpace
  let K (n : ℕ) := Subtype.val '' compactCovering u n
  have hK n : IsCompact (K n) := (isCompact_compactCovering u n).image continuous_subtype_val
  have ku n : K n ⊆ u := by rintro _ ⟨x, -, rfl⟩; exact x.property
  obtain ⟨r, -, hr, lim⟩ := exists_seq_strictMono_tendsto' (show (0 : ℝ≥0) < 1 from zero_lt_one)
  choose F c q m k low using fun n => B.exists_below_compact h hs (hK n) (ku n) (hr n).2
  refine ⟨F, fun n => ⟨c n, q n, m n, k n⟩, fun x hx => ?_⟩
  have l : Tendsto (fun n => (r n : ℝ) * a x) atTop (𝓝 (a x)) := by
    simpa using (NNReal.continuous_coe.continuousAt.tendsto.comp lim).mul_const (a x)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l tendsto_const_nhds _
    (Eventually.of_forall fun n => (m n).le.2 x)
  rcases (a.nonneg x).eq_or_lt with hx0|hx0
  · simp only [← hx0, mul_zero]
    exact Eventually.of_forall fun _ => nonneg _ _
  · obtain ⟨N, hN⟩ := exists_mem_compactCovering (⟨x, hx, hx0⟩ : u)
    exact eventually_atTop.mpr ⟨N, fun n hn =>
      (low n x ⟨_, compactCovering_subset u hn hN, rfl⟩).le⟩

theorem exists_below_lintegral [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {v : ℝ≥0∞} (B : CanBlend Q) (h : Continuous a.height) (hs : IsOpen s)
    (hae : ∀ᵐ x ∂μ, x ∈ s)
    (hv : v < ∫⁻ x, ENNReal.ofReal (a x) ∂μ) :
    ∃ F : Pattern X, F.IsCutoff ∧ Q F.height ∧ F.Margin a ∧ F.carrier ⊆ s ∧
      v < ∫⁻ x, ENNReal.ofReal (F x) ∂μ := by
  obtain ⟨F, hF, l⟩ := B.exists_below_seq h hs
  have k : v < liminf (fun n => ∫⁻ x, ENNReal.ofReal (F n x) ∂μ) atTop := by
    apply lt_of_lt_of_le _ (lintegral_liminf_le (fun n => (F n).measurable.ennreal_ofReal))
    exact hv.trans_le (lintegral_mono_ae (hae.mono fun x hx =>
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (l x hx)).liminf_eq.ge))
  obtain ⟨n, hn⟩ := (eventually_lt_of_lt_liminf k).exists
  obtain ⟨c, q, m, k⟩ := hF n
  exact ⟨_, c, q, m, k, hn⟩

end CanBlend
end OAI.NumberTheory.Langlands.FundamentalCurve.Pattern
