module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.VertexData
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.CompatibleSubdivision
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.CutTransfer

/-!
# Vertices and triangulation theorem

*Arithmetic estimates* §C7 (6518), smooth triangulation.

Completes the proof (`CutSurfaces.of_prerequisites`).
For the vertices argument see CrownCore, then ReseamProof for
compatibility; use that directly.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation

variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
  [T2Space S] {c : Coordinates S} {U : Set S} {π : T → S}

lemma Piece.triangulable (h : Piece U π) (k : Cutting c U) : Triangulable c U π := by
  have := CutCalibration.of_prerequisites.{0}
  exact justTriangles k h

theorem CutSurfaces.of_prerequisites : CutSurfaces where
  split k := k.split
  triangulate k _ _ _ p := p.triangulable k

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation
