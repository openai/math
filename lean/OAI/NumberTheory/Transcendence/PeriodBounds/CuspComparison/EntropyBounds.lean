module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.EntropyBudget
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.DiskBound

/-! # Disk entropy assembly
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

open ThetaGates OAI.NumberTheory.Transcendence.MixedTate.Interpolation
open OAI.Analysis.Harmonic (circleMeasure)
open scoped OAI.Analysis.Harmonic
open scoped UpperHalfPlane
open scoped OAI.NumberTheory.Transcendence.Schanuel

variable {X : Type} [Fintype X] {τ : ℍ} {β : Plane ℝ} {k R C ε : ℝ} {x : X → ℂ}
    {v : Voyage τ β k R x}

/-- Even if measurable, last integrability not needed here.
PhaseTest integrability is immediate by finite range. -/
lemma ink_knot (h : Fair v C ε) (i : X) :
    Budget (fun ζ => ink (v.knot ζ i)) (C*k) := by
  apply Budget.of_integral _ (h.knot_sq i)
  let g (z : X → Plane ℤ) := ink (z i)
  obtain ⟨r,b⟩ := (v.knot_finite.image g).bddAbove
  exact (integrable_const r).mono'
    ((measurable_of_countable g).comp v.knot_meas).aestronglyMeasurable
    (.of_forall fun ζ => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact b (Set.mem_image_of_mem g (Set.mem_range_self ζ)))

lemma fair_weaken {D : ℝ} (hk : 1 ≤ k) (h : Fair v C ε) (le : C ≤ D) : Fair v D ε :=
  ⟨h.cost, fun _ => (h.last_fourth _).trans (by gcongr),
    fun _ => (h.knot_fourth _).trans (by gcongr),
    fun _ => (h.last_sq _).trans (by gcongr),
    fun _ => (h.disp _).trans (by gcongr),
    fun _ => (h.knot_sq _).trans (by gcongr)⟩

-- As generalized in ThetaGates.Manifest.
lemma long_brief [LatticeExcursions] : DiskCostEstimate := by
  -- Extracted from the proof of EntropyReadingBounds.of_prerequisites
  intro B
  obtain ⟨C,c,h⟩ := LatticeExcursions.fair {UpperHalfPlane.I} isCompact_singleton 0 B
  refine ⟨9 + 2*C, ?_⟩
  intro k hk X _ ε hε
  filter_upwards [h k hk (ι := X) ε hε] with R f
  intro x bx v
  have fair := f _ rfl x bx v
  exact ⟨fair_weaken hk fair (by linarith),
    brief v.knot_meas hk (ink_knot fair) le_rfl⟩

theorem EntropyReadingBounds.of_prerequisites [LatticeExcursions] [LatticeExitEstimate] : EntropyReadingBounds where
  truncated B := by
    obtain ⟨C,h⟩ := long_brief B
    refine ⟨C, ?_⟩
    intro k hk X _ x bx ε hε
    obtain ⟨R,hR⟩ := (h k hk (X := X) hε).exists
    obtain ⟨v,_⟩ := LatticeExcursions.exists_square k hk x R
    exact ⟨R,v,hR x bx v⟩
  adrift B := by
    obtain ⟨C,h⟩ := LatticeExitEstimate.ae_disk B
    refine ⟨max C (9 + 2*C), ?_⟩
    intro k hk X _ x bx
    choose f b j df cent rad meas near int sum ui us using fun i => h k hk _ (bx i)
    refine ⟨fun ζ i => j i ζ, fun i => ⟨meas i,_,_,df i,cent i,rad i,near i,
      ui i,(us i).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))⟩, ?_⟩
    exact brief (Measurable.of_eval meas) hk
      (fun i => Budget.of_integral (int i) (sum i)) (le_max_right ..)

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
