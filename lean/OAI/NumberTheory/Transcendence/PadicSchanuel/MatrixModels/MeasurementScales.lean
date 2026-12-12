module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels.TransportEstimates
public import OAI.NumberTheory.Transcendence.PadicSchanuel.MeasurementStage

/-!
# Compatible scales for modular measurements

The growth bounds of a measurement stage give the width and radius hypotheses for
transport along matrices in the auxiliary radix.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MeasurementStage

open OAI.NumberTheory.Transcendence.Schanuel MatrixModels

variable [StateSpace.Facts] {p : ℕ} [Fact p.Prime] {j : CalibrationProblem p} (s : MeasurementStage j)

lemma fits : Fits s.batch s.K s.N s.R :=
  ⟨s.clock.k_large, fun _ ↦ rfl, (Nat.le_succ _).trans s.R_big⟩

lemma mirrorWidth : CompatibleRadixScale s.batch.toScale s.band :=
  s.fits.width

end OAI.NumberTheory.Transcendence.PadicSchanuel.MeasurementStage
