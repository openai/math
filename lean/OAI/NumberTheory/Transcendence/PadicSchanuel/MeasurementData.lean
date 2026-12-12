module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.MeasurementStage
public import OAI.NumberTheory.Transcendence.Schanuel.ThermalSystem.Calibration
public import OAI.NumberTheory.Transcendence.Schanuel.Pairing.Closure
public import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.Transmission

/-!
# Thermal and transmission data

Auxiliary data for a measurement stage, including the paired state family and
broadcasts that transmit recentered flags at the single archimedean slot.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel

open OAI.NumberTheory.Transcendence.Schanuel

variable {p : ℕ} [Fact p.Prime] [StateSpace.Facts] {j : CalibrationProblem p}

/-- MeasurementData equipment. -/
structure MeasurementData (s : MeasurementStage j) where
  E : Pairing.StateFamily s.f
  [kit (i v) : (E i v).Kit]
  B : s.f.I → Broadcast
  T : ∀ i, Transmission (E i ()) (j.plan.pattern (s.f.n i)) (B i) (s.A i)
  H : Pairing.ClosedPairs s.f s.w E

attribute [instance] MeasurementData.kit

variable {s : MeasurementStage j}

abbrev MeasurementData.engine (b : MeasurementData s) (i : s.f.I) := b.E i ()

end OAI.NumberTheory.Transcendence.PadicSchanuel
