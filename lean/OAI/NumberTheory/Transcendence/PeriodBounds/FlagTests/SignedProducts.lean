module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Chart
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.GeneratorFamilies

/-!
# Aligned product of signed tiles
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
open OAI.NumberTheory.Transcendence.Schanuel
open GHZ (Tile)

variable {n : ℕ} {X Y : Type} [Fintype X]

def only_axis (X : Type) : (Fin 1 → X) ≃ X := Equiv.funUnique _ _

def split_axis (X : Type) : (Fin (n+1) → X) ≃ X × (Fin n → X) := (Fin.consEquiv _).symm

def panes (g : AddCommGroup X) : {n : ℕ} → Pos n → Tile (Fin n → X)
  | 0, _ => Tile.curtain _ 0 0
  | 1, p => (pane g (p.1 0) (p.2 0)).rows (only_axis X)
  | _+2, p => ((pane g (p.1 0) (p.2 0)).prod (panes g p.tail)).rows (split_axis X)

def Plan.tile {g : AddCommGroup X} {k : AddCommGroup Y} (q : Plan g k n) (p : Pos n) :
    Tile Y :=
  (panes g (q.pos p)).rows q.E.toEquiv

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
