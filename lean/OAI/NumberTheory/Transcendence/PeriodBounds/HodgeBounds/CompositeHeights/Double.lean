module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# *Arithmetic estimates*, H4d and K3loop: doubling two operators

The underlying type is system (`X`) times modes (`Y`), with doubled mode index
`(b, y)`. The block index has `false` first.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights

@[expose] public section

variable {X Y R : Type}

local notation "Op" => Matrix (X × Y) (X × Y) R
local notation "DOp" => Matrix (X × Bool × Y) (X × Bool × Y) R

def stack (A B C D : Op) : DOp := .of fun
  | (x, false, y), (z, false, w) => A (x, y) (z, w)
  | (x, false, y), (z, true, w) => B (x, y) (z, w)
  | (x, true, y), (z, false, w) => C (x, y) (z, w)
  | (x, true, y), (z, true, w) => D (x, y) (z, w)

variable [CommRing R] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

noncomputable section

open Classical in
/-- For a forward-step product paired with an intended backward-step product. We
bundle this as a unit. The fallback case in the definition is unused:
`DoubleClaim` gives exactly the displayed formula for the value. -/
def double (A B : Op) : Units DOp :=
  let T := stack (A + A - A * B * A) (A * B - 1) (1 - B * A) B
  if h : IsUnit T then h.unit else 1

def DoubleClaim : Prop :=
  ∀ (X Y R : Type) [CommRing R] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (A B : Matrix (X × Y) (X × Y) R),
    (double A B).val =
      stack 1 A 0 1 * stack 1 0 (-B) 1 * stack 1 A 0 1 * stack 0 (-1) 1 0 ∧
    (double A B).val = stack (A + A - A * B * A) (A * B - 1) (1 - B * A) B ∧
    (double A B).val.det = 1 ∧
    (stack 1 A 0 1).det = 1 ∧ (stack 1 0 (-B) 1).det = 1 ∧
    (stack (X := X) (Y := Y) (R := R) 0 (-1) 1 0).det = 1 ∧
    (A * B = 1 → B * A = 1 → (double A B).val = stack A 0 0 B)

end
end

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights
