module

public import OAI.NumberTheory.Transcendence.Schanuel.Interpolation.Veronese
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Disc
public import OAI.NumberTheory.Transcendence.Schanuel.Register.Products

/-!
# Disk interpolation conditions for a descending chain
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Interpolation

open Growth MovingFlags Filter Topology
open scoped Alphabet

variable {ι : Type} [StateSpace.Facts] {M : DigitScale ι} {d : ℕ}

/-- Veronese interpolation on the string register. -/
def VeroneseDisk (x : Fin d → FullRegister M Unit) : Prop :=
  ∀ r : ι → ℝ, (∀ i, 0 < r i) → Tendsto r M.U (𝓝 0) →
    Disc (fun z => Register.push
      (matrixGerm M.U fun i => vine d (r i * (z i : ℂ)))
      (Register.lineup x))

/-- Horizontal disk interpolation. -/
def Flow (x : Fin d → FullRegister M Unit) : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] (deg : α → Fin d)
    {g : ι → ℂ → Matrix α α ℂ},
    ShrinkingDisk M.U (fun j => ((deg j).val : ℤ)) g →
    Disc (fun z => Register.push
      (matrixGerm M.U fun i => g i (z i))
      (Register.lineup fun j => x (deg j)))
