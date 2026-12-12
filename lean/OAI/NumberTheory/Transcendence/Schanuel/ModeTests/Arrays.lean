module

public import OAI.NumberTheory.Transcendence.Schanuel.Calibration.Selection
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Cell
public import OAI.NumberTheory.Transcendence.Schanuel.Window.Coordinates

/-! # Array indices for mode tests (§K5)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ModeTests

open Tensor
open Calibration Presentation

variable [Sound] {p : Plan}

/-- A family of points on a given rack over the selected foam. -/
abbrev On (f : SelectedScales p) (X : Rack) :=
  ∀ i s, Cell (f.env i s) (X.post p (f.n i))

/-- Adjoin modes. -/
abbrev Modes (X : Rack) (width : ℕ → ℕ → ℕ) [∀ n b, NeZero (width n b)] :
    Rack := fun n => (Window.rack (width n)).prod (X n)

abbrev full (P : ℕ → ℕ) (m : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ := fun n b => P n * m n b

end OAI.NumberTheory.Transcendence.Schanuel.ModeTests
