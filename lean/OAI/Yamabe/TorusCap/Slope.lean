module

public import Mathlib.Data.Fintype.Basic

/-!
The two meridian multiplicities at index `k` are `2` and `8 * k + 3`.
-/

namespace OAI

@[expose] public section

namespace Yamabe.TorusCap

/-- All slopes we consider. -/
inductive Slope
  | old
  | new (k : ℕ)
deriving DecidableEq, Inhabited

/-- Multiplicity: degree of the meridian in the axial direction. -/
def Slope.multiplicity : Slope → ℕ
  | .old => 2
  | .new k => 8 * k + 3

/-- The index of the new filling, extended by zero on the old slope. -/
def Slope.index : Slope → ℕ
  | .old => 0
  | .new k => k

/-- The original or the new filling of the common exterior. -/
inductive FillingSide
  | old
  | new
deriving DecidableEq, Inhabited

instance : Fintype FillingSide := ⟨{.old, .new}, by intro p; cases p <;> simp⟩

abbrev FillingSide.slope (k : ℕ) : FillingSide → Slope
  | .old => .old
  | .new => .new k

/-- Formula for the desired absolute degree on the new slope. -/
def fillingDegreeFormula (k : ℕ) : ℕ := ((8 * k + 3) ^ 2 - 1) ^ 2 / 32

end Yamabe.TorusCap

end

end OAI
