module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ConstantExtensions

/-!
# Nozzle: controlling the gap

Exhibit the specific asymptotics within *Arithmetic estimates* L12897–12937 (delta pin).
Credits as SparkSteam. Finite-band estimate.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates

open SurfaceMetric SurfaceEnergy Heat Filter CuspComparison StateSpace Touchdown
open scoped UpperHalfPlane Topology

namespace Nozzle

/-- Both right-hand sides of L12933–4 are small
(energy times t); so is δ itself. -/
structure Mist (t δ J scale : ℝ) : Prop where
  gap : δ^2 ≤ scale
  spread : (2 * δ + √(2*t*J))^2 ≤ scale
  drip : t * J + δ^2 / 2 ≤ scale

variable [Digit] {ι : Type} [Finite ι] {α : Type} {A : α → Arena}

structure Test (l : Filter α) (k : α → ℝ) (R : LevelThreeModel) (hc : Coast R.g R.p)
    (f a b : ∀ i, ℍ → ComplexState (A i) .unit ι) : Prop where
  reference : ∃ W : ℝ, 0 < W ∧ ∀ᶠ i in l, ∀ z, dist (b i z) (f i z) ^ 2 ≤ W * Real.log (k i)
  transfer (U : ℝ) (hU : 0 < U) (K' : Set ℍ) (hc' : IsCompact K') (ε : ℝ) (hε : 0 < ε) :
    ∃ K : Set ℍ, IsCompact K ∧ ∃ η : ℝ, 0 < η ∧
    ∀ᶠ i in l,
      ∀ (n : ℕ) (p : JointEstimates R hc (A i) ι n),
      p.cost ≤ U / k i →
      (∀ z ∈ K, dist (p.enter (band (a i) n z)) (p.field z) ^ 2 ≤ η * Real.log (k i)) →
      let first := p.enter ∘ band (f i) n
      (∀ z ∈ K', dist (first z) (p.field z) ^ 2 ≤ ε * Real.log (k i)) ∧
        ∀ t, 0 ≤ t → t ≤ η * (k i * Real.log (k i)) →
        Mist t (d₂ R.g R.p first p.field) p.cost (ε * Real.log (k i))

end Nozzle

/-- The delta estimate in Theorem F.16. -/
structure NozzleClaim : Prop where
  compare [Digit] [OriginalSpaceLaws] {α : Type} (w : ThetaSystems α) (l : Filter α)
    (m : ∀ i, Meter (w.A i)) (v) :
    AsymptoticMeasurements l w.k m → ControlledSeed l w.k m .unit plusQ v →
    let a := fun i => complexMaxwell .unit (v i)
    ∀ (ι : Type) [Finite ι] [Nonempty ι]
      (f : ∀ i, ℍ → ComplexState (w.A i) .unit ι),
      (∀ i, Balanced (f i)) → (∀ i, LocallyLipschitz (f i)) →
      Tendsto (fun i => dist (f i UpperHalfPlane.I)
        (cfamily fun _ => a i) ^ 2 / Real.log (w.k i)) l (𝓝 0) →
      ∀ (R : LevelThreeModel) (hc : Coast R.g R.p),
        Nozzle.Test l w.k R hc f (fun i => constellation ι (a i))
          (fun i => reference (w.A i) ι)

end OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates
