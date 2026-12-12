module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.MeasurementData

/-!
# Existence of a calibrated measurement stage

The measurement has activity at least a/48 for each fixed band, independently of its width.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel

open OAI.NumberTheory.Transcendence.Schanuel OAI.NumberTheory.Transcendence.Schanuel.Calibration Pairing

/-- Carry additional requirements, such as comparison tests, on the calibration. -/
public abbrev MeasurementStage.Rider {p : ℕ} [Fact p.Prime] (j : CalibrationProblem p) :=
  ∀ (f : SelectedScales j.plan) (E : StateFamily f) (w : Waist j.plan), ClosedPairs f w E → Prop

/-- From admissible pairs at every waist, obtain a measurement stage satisfying
the same calibration requirements. -/
@[expose] public def CalibratedStageExistence : Prop :=
  ∀ [StateSpace.Facts] {p : ℕ} [Fact p.Prime] (j : CalibrationProblem p) (r : MeasurementStage.Rider j),
    (∃ (f : SelectedScales j.plan) (E : StateFamily f),
      (∀ i v, Nonempty (E i v).Kit) ∧ ∀ w, ∃ H, r f E w H) →
    ∀ N R₀ : ℕ, ∃ (s : MeasurementStage j) (b : MeasurementData s), s.N = N ∧ R₀ ≤ s.R ∧ r s.f b.E s.w b.H

end OAI.NumberTheory.Transcendence.PadicSchanuel
