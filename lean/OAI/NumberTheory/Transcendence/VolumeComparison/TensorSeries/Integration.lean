module

public import OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries.SmallMean
public import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.MeanEstimate

/-!
# Integration adapters

For comparison. Product adapter as BallAverages/LogAverage's Fubini (and
earlier, esp. OAI.NumberTheory.PadicHodge.Mahler.Mean), here with envelope Fund.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison
open MeasureTheory Filter Topology

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} {ν : Measure Ξ}
  {a b : ℝ}

/-- Fubini, for visible charges. -/
theorem Fund.fiber [SFinite μ] [SFinite ν]
    {g : Ω → ℝ} (p : Fund μ g a)
    {f : Ω × Ξ → ℝ} (nn : ∀ z, 0 ≤ f z) (m : Measurable f)
    (hi : ∀ᵐ ω ∂μ, Fund ν (fun x => f (ω,x)) (g ω)) :
    Fund (μ.prod ν) f a := by
  have c := p.mono m.aestronglyMeasurable.integral_prod_right'.aemeasurable
    (hi.mono fun _ h => ⟨integral_nonneg_of_ae h.clean, h.mean⟩)
  have i : Integrable f (μ.prod ν) := by
    rw [integrable_prod_iff m.aestronglyMeasurable]
    simp only [Real.norm_of_nonneg (nn _)]
    exact ⟨hi.mono fun _ h => h.integrable,c.integrable⟩
  exact ⟨.of_forall nn, i, (integral_prod f i).le.trans c.mean⟩

theorem Tracks.by_payment [IsFiniteMeasure μ]
    {s : Set Ω} (ms : MeasurableSet s)
    {obs : Ω → ℝ} (m : Measurable (s.indicator obs))
    {f : Ξ → Ω} (mp : MeasurePreserving f ν μ)
    {u : ℝ → Ω → ℝ}
    (lim : ∀ ω ∈ s, Tendsto (fun h => u h ω) atTop (𝓝 (obs ω)))
    (pay : ∀ᶠ h in atTop, ∃ g, Fund ν g b ∧
      ∀ᵐ x ∂ν, f x ∈ s → |u h (f x) - a| ≤ g x) :
    Tracks μ s obs a b := by
  choose L hi gs pg le using fun n : ℕ => frequently_atTop.mp pay.frequently n
  obtain ⟨g,p,r⟩ := Fund.roll pg
  let v ω := obs ω - a
  let j := s.indicator v
  have mj : Measurable j := by
    have e : j = fun ω => s.indicator obs ω - s.indicator (fun _ => a) ω := by
      ext ω; by_cases w : ω ∈ s <;> simp [j,v,w]
    rw [e]; exact m.sub (measurable_const.indicator ms)
  have q : Fund ν (fun x => |j (f x)|) b := by
    refine p.mono ((mj.comp mp.measurable).norm.aemeasurable) ?_
    filter_upwards [p.clean,r,ae_all_iff.mpr le] with x nn ro ge
    refine ⟨abs_nonneg _, ?_⟩
    by_cases hw : f x ∈ s
    · simp only [j, Set.indicator_of_mem hw]
      have t := (lim (f x) hw).comp (tendsto_atTop_mono hi tendsto_natCast_atTop_atTop)
      refine le_of_forall_lt_imp_le_of_dense fun k hk => ro _ ?_
      exact ((t.sub_const a).abs.eventually_const_le hk).mono fun n h => h.trans (ge n hw)
    · simpa [j,hw] using nn
  have i : Integrable j μ :=
    (integrable_norm_iff mj.aestronglyMeasurable).mp
      ((mp.integrable_comp mj.norm.aestronglyMeasurable).mp q.integrable)
  refine ⟨m, ?_, ?_⟩
  · have h : IntegrableOn v s μ := (integrable_indicator_iff ms).mp i
    rw [show obs = v + (fun _ => a) from funext fun _ => (sub_add_cancel _ _).symm]
    exact h.integrable.add (integrable_const _)
  · have e : s.indicator (fun ω => |obs ω - a|) = fun ω => |j ω| := by
      ext ω; by_cases hw : ω ∈ s <;> simp [j,v,hw]
    rw [← integral_indicator ms,e,← mp.map_eq]
    exact (integral_map mp.measurable.aemeasurable mj.norm.aestronglyMeasurable).le.trans q.mean

theorem Tracks.zero_obs [IsFiniteMeasure μ]
    {s : Set Ω} (b : ℝ) (hb : 0 ≤ b) :
    Tracks μ s (fun _ => (0:ℝ)) 0 b := by
  constructor
  · rw [Set.indicator_zero]; exact measurable_const
  · exact integrable_const _
  · simpa

end OAI.NumberTheory.Transcendence.VolumeComparison
