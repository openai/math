module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellAction

/-!
# Instance indexing convenience for cell spaces

Search for e.g. `Wires (Cell W)` can miss the ordinary instance
when W is a reducible constructor (such as a calibration
environment); avoid indexing on the post type derived from W.
These are low-priority aliases, definitionally the same instances.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Pairing.CellIndex

open Circuit Presentation

variable {ι : Type} (W : Env ι) [Sound] [HasCellAction]

@[reducible] instance (priority := low) wires :
    Wires (R := no_index (ThermalReg W.thermalScale)) (Cell W) := HasCellAction.wires W

@[reducible] instance (priority := low) anchor :
    Anchor (R := no_index (ThermalReg W.thermalScale)) (Cell W) := by infer_instance

instance (priority := low) rig :
    IsometricGates (R := no_index (ThermalReg W.thermalScale)) (Cell W) := by infer_instance

instance (priority := low) market :
    LatticeAction (R := no_index (ThermalReg W.thermalScale)) (Cell W) := by infer_instance

end OAI.NumberTheory.Transcendence.Schanuel.Pairing.CellIndex
