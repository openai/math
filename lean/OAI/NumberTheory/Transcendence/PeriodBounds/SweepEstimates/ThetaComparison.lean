module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ThetaInput

/-!
# *Arithmetic estimates* Theorem F.16
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates

open CuspComparison StateSpace SurfaceMetric Filter
open scoped UpperHalfPlane Topology

/-- Permissible heat times. -/
structure Warmup {α : Type} (l : Filter α) (k s : α → ℝ) : Prop where
  nonneg (i) : 0 ≤ s i
  early : Tendsto (fun i => s i / (k i * Real.log (k i))) l (𝓝 0)

/-- Theta comparison. -/
structure SteamClaim : Prop where
  compare [Digit] [OriginalSpaceLaws] {α : Type} (w : ThetaSystems α) (l : Filter α)
    (m : ∀ i, Meter (w.A i)) (v) :
    AsymptoticMeasurements l w.k m → ControlledSeed l w.k m .unit plusQ v →
    let a := fun i => complexMaxwell .unit (v i)
    ∀ (ι : Type) [Finite ι] [Nonempty ι]
      (f : ∀ i, ℍ → ComplexState (w.A i) .unit ι),
      (∀ i, Balanced (f i)) → (∀ i, LocallyLipschitz (f i)) →
      Tendsto (fun i => dist (f i UpperHalfPlane.I)
        (cfamily fun _ => a i) ^ 2 / Real.log (w.k i)) l (𝓝 0) →
      ∀ (R : LevelThreeModel) (s : α → ℝ), Warmup l w.k s → Gentle l R.p f w.k s
  sample {α : Type} (l : Filter α) (k : α → ℝ)
    (hk : ∀ i, 1 ≤ k i) (grows : Tendsto k l atTop) :
    Warmup l k (shallow ∘ k) ∧ ∀ i, 1 < k i → 0 < shallow (k i)

end OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates
