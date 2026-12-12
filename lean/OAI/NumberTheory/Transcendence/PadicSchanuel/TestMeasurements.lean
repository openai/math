module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.MeasurementStage
public import OAI.NumberTheory.Transcendence.PadicSchanuel.ApproximationData
public import OAI.NumberTheory.Transcendence.PadicSchanuel.FilteredTests
public import OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels.SubmoduleReading

/-!
# Measurements of filtered tests

Evaluate each of the filtered tests with the archimedean flag measurement.
The test determines whether to use the common or arc specialization.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel

open OAI.NumberTheory.Transcendence.Schanuel

variable {p n : ℕ} [Fact p.Prime]

abbrev Packet.filteredTests {I : Type} {c : GrowthScale I} {z : Fin n → ℂ_[p]} {t : ℂ_[p]}
    {tc : ℂ} {L : ℕ} (P : Packet c z t tc L)
    (w d R : ℕ) (hd : 0 < d) (hdR : d < R) : FilteredTestSystem :=
  ⟨n, P.h, w, d, R, P.sel, hd, hdR⟩

def FilteredTestSystem.measurements [StateSpace.Facts] {j : CalibrationProblem p} (r : FilteredTestSystem) (s : MeasurementStage j) (L : ℕ)
    (profs : Bool → MovingFlags.Profile s.f.V r.Wire) (t : FilteredTestSystem.Test) : ℝ :=
  MatrixModels.valAt (L := L) (s.m.x (profs t.arc)) (fun _ => r.seat t _)

end OAI.NumberTheory.Transcendence.PadicSchanuel
