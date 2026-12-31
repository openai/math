module

public import OAI.NumberTheory.Langlands.TimeGroup.Beta
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Positive time marginal of contact

See P2 after Theorem 20.3.8. The measure on the time axis is given explicitly.
We prove convergence of masses of far translates of any bounded measurable
set, along shifts in a subgroup of the matching period.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.TimeGroup

open Filter _root_.MeasureTheory Set _root_.Topology
open scoped ENNReal

def density (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 - Real.exp (-2*t))⁻¹)

def positiveMarginal (p : ℝ) : Measure ℝ :=
  (if p = 0 then volume.withDensity density
    else ENNReal.ofReal p • Measure.count.restrict (grid p)).restrict (Ioi 0)

@[simp] lemma positiveMarginal_zero :
    positiveMarginal 0 = (volume.withDensity
      (fun t => ENNReal.ofReal ((1 - Real.exp (-2*t))⁻¹))).restrict (Ioi 0) := by
  rw [positiveMarginal, ite_eq_left rfl]; rfl

lemma positiveMarginal_pos {p : ℝ} (hp : 0 < p) :
    positiveMarginal p = (ENNReal.ofReal p • Measure.count.restrict (grid p)).restrict (Ioi 0) := by
  rw [positiveMarginal, ite_eq_right hp.ne']

private lemma tendsto_density : Tendsto density atTop (𝓝 1) := by
  have h := Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2:ℝ) < 0))
  have hinv := (h.const_sub 1).inv₀ (by norm_num)
  unfold density
  simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp hinv

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {D : ClosedSubgroup (TimeGroup G)} {p : ℝ}

private def rate (p : ℝ) : ℝ → ℝ≥0∞ := if p = 0 then density else fun _ => 1

private lemma measurable_rate : Measurable (rate p) := by
  unfold rate
  split
  · unfold density; fun_prop
  exact measurable_const

private lemma tendsto_rate : Tendsto (rate p) atTop (𝓝 1) := by
  unfold rate
  split
  · exact tendsto_density
  exact tendsto_const_nhds

private lemma rate_eqn (hp : HasPeriod D p) :
    positiveMarginal p = (((beta D).map (tau D)).withDensity (rate p)).restrict (Ioi 0) := by
  obtain rfl|hp' := hp.nonneg.eq_or_lt
  · rw [hp.beta_time_zero, rate, ite_eq_left rfl, positiveMarginal, ite_eq_left rfl]
  · rw [positiveMarginal_pos hp', ← hp.beta_time_pos hp', rate, ite_eq_right hp'.ne']
    simp

/-- Positive time marginal approaches the normalized Haar time mass on bounded regions. -/
lemma HasPeriod.marginal_tendsto (hp : HasPeriod D p)
    {μ : Measure ℝ} (hμ : μ.restrict (Ioi 0) = positiveMarginal p)
    {S : Set ℝ} (hS : MeasurableSet S) (hSc : IsCompact (closure S)) :
    Tendsto (fun a => μ {t | -(tau D a) + t ∈ S}) (comap (tau D) atTop)
      (𝓝 (beta D (tau D ⁻¹' S))) := by
  have hm := (continuous_tau D).measurable
  let T := tau D ⁻¹' S
  have hT : MeasurableSet T := hS.preimage hm
  obtain ⟨x,hx⟩ := hSc.bddBelow
  have ht : Tendsto (tau D) (comap (tau D) atTop) atTop := tendsto_comap
  let f (a d : D) := rate p (tau D a + tau D d)
  have hav : Tendsto (fun a => ∫⁻ d in T, f a d ∂beta D) (comap (tau D) atTop)
      (𝓝 (∫⁻ _ in T, 1 ∂beta D)) := by
    apply tendsto_lintegral_filter_of_dominated_convergence (fun _ => 2)
    · exact Eventually.of_forall fun _ => measurable_rate.comp (measurable_const.add hm)
    · obtain ⟨b,hb⟩ := eventually_atTop.1
        ((tendsto_rate (p := p)).eventually (gt_mem_nhds (by norm_num : (1:ℝ≥0∞) < 2)))
      filter_upwards [ht.eventually (eventually_ge_atTop (b-x))] with a ha
      filter_upwards [ae_restrict_mem hT] with d hd
      have : x ≤ tau D d := hx (subset_closure hd)
      exact le_of_lt (hb _ (by linarith))
    · rw [setLIntegral_const]
      exact ENNReal.mul_ne_top (by simp)
        (lt_of_le_of_lt (measure_mono (preimage_mono subset_closure))
          ((proper_tau D).isCompact_preimage hSc).measure_lt_top).ne
    · exact Eventually.of_forall fun d =>
        tendsto_rate.comp (tendsto_atTop_add_const_right _ _ ht)
  simp only [setLIntegral_one] at hav
  apply hav.congr'
  filter_upwards [ht.eventually (eventually_gt_atTop (-x))] with a ha
  let U := {t | -(tau D a) + t ∈ S}
  have hU : MeasurableSet U := hS.preimage (measurable_const.add measurable_id')
  have hs : U ⊆ Ioi 0 := by
    intro t h
    have : x ≤ -(tau D a) + t := hx (subset_closure h)
    exact mem_Ioi.mpr (by linarith)
  have hs' (m : Measure ℝ) : (m.restrict (Ioi 0)) U = m U := by
    rw [Measure.restrict_apply hU, inter_eq_left.mpr hs]
  symm
  rw [← hs' μ, hμ, rate_eqn hp, hs', withDensity_apply _ hU,
    ← lintegral_indicator hU, lintegral_map (measurable_rate.indicator hU) hm,
    ← lintegral_mul_left_eq_self _ a, ← lintegral_indicator hT]
  apply lintegral_congr; intro d
  by_cases h : d ∈ T
  · have : tau D (a*d) ∈ U := by simpa [T,U,tau_mul] using h
    rw [indicator_of_mem this, indicator_of_mem h, tau_mul]
  · have : tau D (a*d) ∉ U := by simpa [T,U,tau_mul] using h
    rw [indicator_of_notMem this, indicator_of_notMem h]

end OAI.NumberTheory.Langlands.TimeGroup
