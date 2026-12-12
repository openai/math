module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.PoissonExtension

/-! Radial convergence in measure on the circle. -/

public section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
open Filter MeasureTheory OAI.Analysis.Harmonic
open scoped Topology

lemma inner_good {Y : Type*} [MetricSpace Y] {f : ℂ → Y} {b : Circle → Y}
    (hc : ContinuousOn f (Metric.ball 0 1)) (exc : ∀ᵐ ζ ∂circleMeasure, Radial f ζ (b ζ))
    {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[<] 1,
      circleMeasure.real {ζ : Circle | δ ≤ dist (f (r * (ζ:ℂ))) (b ζ)} < ε := by
  by_contra bad
  obtain ⟨r, rt, fail⟩ := exists_seq_forall_of_frequently ((not_eventually.mp bad).and_eventually climbs)
  let loop n (ζ : Circle) := f (r n * (ζ:ℂ))
  have cv : TendstoInMeasure circleMeasure loop atTop b :=
    tendstoInMeasure_of_tendsto_ae
      (fun n => (on_ring hc (fail n).2).aestronglyMeasurable)
      (exc.mono fun _ hx => (show Tendsto _ _ _ from hx).comp rt)
  let B n := {ζ | δ ≤ dist (loop n ζ) (b ζ)}
  have rare : Tendsto (fun n => circleMeasure.real (B n)) atTop (𝓝 0) := by
    simpa only [ENNReal.toReal_zero] using!
      (ENNReal.tendsto_toReal (by simp : (0:ENNReal) ≠ ⊤)).comp
        (tendstoInMeasure_iff_dist.mp cv δ hd)
  obtain ⟨n, hn⟩ := (rare.eventually (gt_mem_nhds he)).exists
  exact (fail n).1 hn

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
