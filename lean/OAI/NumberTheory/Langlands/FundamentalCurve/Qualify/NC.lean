module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat
public import OAI.NumberTheory.Langlands.TensorSb

/-!
# Notation for neutral cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith}

/-- A cut on a neutral wire. -/
abbrev NC (A : R.N) := (R.ofN A).Cut

variable [R.NeutralTensor] (A C : R.N)

/-- Cylinder on the first factor. -/
abbrev wl (X : NC A) : NC (A ⊗ₒ C) :=
  (tRight (R.ofN C).gen).sub X

/-- Cylinder on the second factor. -/
abbrev wr (Y : NC C) : NC (A ⊗ₒ C) :=
  (tLeft (R.ofN A).gen).sub Y

/-- Cell rectangle. -/
def tile (X : NC A) (Y : NC C) : NC (A ⊗ₒ C) :=
  wl A C X ⊓ wr A C Y

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
