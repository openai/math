module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Cell
public import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Geodesic

/-!
# CAT instances for presentations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace Presentation

variable [Sound] {ι : Type} {W : Env ι}

instance {X : Reg ι} : CAT.Space (Space W X) := ShiftedLattice.isCAT

variable {X : ThermalReg W.thermalScale}

instance : CAT.Space (Cell W X) := ShiftedLattice.isCAT

@[simp]
theorem Cell.point_chord (x y : Cell W X) (t) :
    (CAT.chord x y t).point = CAT.chord x.point y.point t :=
  Cell.isometry_point.map_chord x y t
