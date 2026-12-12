module

public import OAI.NumberTheory.Transcendence.Schanuel.Disk.System
public import OAI.NumberTheory.Transcendence.Schanuel.Calibration.Selection
public import OAI.NumberTheory.Transcendence.Schanuel.Pairing.Index

/-!
# Disk instances in calibration clouds

`atHeat` applies to the environment at each selected calibration scale.
As in `CellIndex`, also supply low-priority instance aliases for
environments made with reducible constructors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Pairing
open Presentation Circuit ShiftedLattice Calibration CAT

instance (priority := low) atHeat {p : Plan} (f : SelectedScales p) (i : f.I) (s : p.P) :
    Disk.AtHeat (f.env i s) :=
  ⟨rfl⟩

namespace CellIndex
variable [Sound] [HasCellAction] [Stabilize.{1, 1}] [Disk.HasSystem]
variable {ι : Type} {W : Env ι} [Disk.AtHeat W] {A : ThermalReg W.thermalScale}

@[reducible] instance (priority := low) wSpace :
    WSpace (Stable (R := no_index (ThermalReg W.thermalScale)) (Cell W) A) := by infer_instance

instance (priority := low) wOrder :
    WOrder (Stable (R := no_index (ThermalReg W.thermalScale)) (Cell W) A) := by infer_instance

instance (priority := low) diskSpace :
    DiskSpace (Stable (R := no_index (ThermalReg W.thermalScale)) (Cell W) A) := by infer_instance

instance (priority := low) wet :
    PreservesInterpolation (R := no_index (ThermalReg W.thermalScale))
      (Stable (R := no_index (ThermalReg W.thermalScale)) (Cell W)) := by infer_instance

instance (priority := low) gauge :
    Disk.Gauge (w := no_index W.thermalScale)
      (Stable (R := no_index (ThermalReg W.thermalScale)) (Cell W)) := by infer_instance

end CellIndex
