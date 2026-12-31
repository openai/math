module

public import OAI.NumberTheory.Langlands.GaloisBasic
public import OAI.NumberTheory.Langlands.FRep.Defs
public import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# Based representations in blocks

Small interface for local obstructions and arithmetic archives (P7 weighted traces
and rational effectivity). Passing to the minimal realization of a matrix coefficient
and choosing dual coordinates from its orbit lets us work with **row blocks**
in both arguments. The coefficient field is not visible to the local argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge

/-- An integral representation with `r` blocks of `s` coordinates each. -/
structure Blocks (p : ℕ) [Fact p.Prime] where
  r : ℕ
  s : ℕ
  [nr : NeZero r]
  [ns : NeZero s]
  ρ : AbsGal ℚ →* Matrix (Fin r × Fin s) (Fin r × Fin s) ℤ_[p]
  continuous : ∀ x y, Continuous (fun g => ρ g x y)

namespace Blocks

attribute [instance] nr ns

variable {p : ℕ} [Fact p.Prime] (B : Blocks p)

/-- Coordinate indices within a block. -/
abbrev Y := Fin B.s

/-- Coordinate indices. -/
abbrev X := Fin B.r × B.Y

/-- One row block of the representation. -/
def row (i : Fin B.r) (g : AbsGal ℚ) : Matrix B.Y B.X ℤ_[p] :=
  Matrix.of fun j x => B.ρ g (i, j) x

theorem row_mul (i : Fin B.r) (g h : AbsGal ℚ) :
    B.row i (g * h) = B.row i g * B.ρ h := by
  unfold row
  rw [map_mul]
  rfl

def ρQ : AbsGal ℚ →* Matrix B.X B.X ℚ_[p] :=
  (algebraMap ℤ_[p] ℚ_[p]).mapMatrix.toMonoidHom.comp B.ρ

def rep : FRep ℚ_[p] (AbsGal ℚ) :=
  .of (Matrix.toLinAlgEquiv'.toMonoidHom.comp B.ρQ)

end Blocks

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge
