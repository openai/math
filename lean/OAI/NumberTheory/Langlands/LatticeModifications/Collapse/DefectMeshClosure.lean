module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.DefectMesh
public import OAI.NumberTheory.Langlands.Probe.SubLine.Patch
public import OAI.NumberTheory.Langlands.DG.Hull
import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Repair.Budget
import OAI.NumberTheory.Langlands.DG.TwHull
import OAI.NumberTheory.Langlands.DG.Weak

/-! Closure for mesh repair. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse
open DG Probe

theorem defectMeshTheorem [SubLine.BoxAPI.{0}] [BoxedAPI] [MoritaLaw] :
    DefectMeshTheorem := by
  apply Repair.meshTheorem
  intro d L A _
  exact (tw.pre_ι _ A).2.1.full

end OAI.NumberTheory.Langlands.LatticeModifications.Collapse
