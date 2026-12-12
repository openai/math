module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FixedScaleAccuracy
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.StepComparison
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Metric
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Ambient
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Core

/-!
# External-mark playback

An observation about the metric accuracy of a raw marker,
uniform over bands.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Filter _root_.Topology LimitStates HodgeBounds OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

namespace BandFamily.Shows

variable [Digit] {α : Type} {B : Batch α} {t : Therm} {I : Type} [Finite I]
  [B.VanishingBatch] [FullBand.Core] [AmbientSpace.AmbientFacts] [StateSpace.CoreFacts]

variable {k : LogScale B.U}

/-- Uniform in band *even at the level of representatives*
of the mega step; no need to actually have the two tail bounds
for that particular representative. -/
theorem step_dist (tr : B.Trace k) {x : BandFamily B t I} {a}
    (hx : x.Shows a) {j} (h : a.StepAt j) :
    ∀ ε > (0 : ℝ), ∀ᶠ i in B.U, ∀ C : DigitBand I,
      dist ((x i).restrict C) (C.step _ t (j i)) ≤ ε * √(Real.log (k.height i)) := by
  obtain ⟨y,b,hy,ht⟩ := h
  have he := (hx.sq hy).trans a.sq_self
  have hl := (B.eval_eq_zero_iff (f := _)).mp he
  obtain ⟨K,hK⟩ := StateSpace.tail_bounds (ι := I) t.width b
  intro ε hε
  have hc := ((Real.tendsto_sqrt_atTop.comp k.log.grows).const_mul_atTop
    (half_pos hε)).eventually (eventually_ge_atTop K)
  filter_upwards [ht, hc, hl.eventually (ge_mem_nhds (show 0 < (ε/2)^2 by positivity))]
    with i hi hK' hd C
  have g := AmbientSpace.dist_restrict C (StateSpace.lives (x i)) (AmbientSpace.step_lives (j i))
  rw [AmbientSpace.restrict_step] at g
  refine g.trans ((dist_triangle _ (y i).val _).trans ?_)
  rw [← add_halves ε, add_mul]
  refine add_le_add ?_ (((hK le_rfl).2 hi.low hi.high).trans hK')
  change B.weight i * _ ≤ _ at hd
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (tr.log_pos i).le]
  rw [tr.weight, inv_mul_le_iff₀ (tr.log_pos i), mul_comm] at hd
  exact hd

theorem playedBack (tr : B.Trace k) {x : ComplexBandFamily B t I} {a} (hx : x.Shows a)
    (h : a.StepAt 0) :
    IsExternalMark (I := I) k t (fun i K => (x i).restrict (K.all _)) :=
  fun ε hε => (hx.step_dist tr h ε hε).mono fun _ hi _ => ⟨StateSpace.caps_restrict _ _, hi _⟩

end BandFamily.Shows

end OAI.NumberTheory.Transcendence.PeriodBounds
