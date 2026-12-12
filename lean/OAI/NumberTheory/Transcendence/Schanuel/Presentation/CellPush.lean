module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellAction
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellRelations

/-!
# Gates as pushes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Circuit

variable {ι : Type}

lemma MatrixIso.peer {w : ThermalScale ι} {A B : ThermalReg w} (g : A ⇝ B) :
    ComparableDims w A B :=
  ⟨Pace.fits_of_eq g.bulk_eq, Pace.fits_of_eq g.bulk_eq.symm⟩

variable {W : Env ι} [Sound] [HasCellAction] {A B : ThermalReg W.thermalScale}

lemma Cell.pushes_run (g : A ⇝ B) (x : Cell W A) :
    Pushes x (run g x) g.mat where
  peer := g.peer
  surj := g.surj
  push := (Cell.run_val g x).symm
