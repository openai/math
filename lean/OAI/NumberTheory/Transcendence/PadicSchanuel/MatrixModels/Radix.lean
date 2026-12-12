module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# The auxiliary prime-power radix

Associate binary width `b` to the power `L ^ Nat.log L (2 ^ b)`. The auxiliary module
consists of column vectors, and labels record two modular coordinates per index.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels

variable (L b : ℕ)

/-- Auxiliary width (round **down**). Even zero allowed. -/
def depth : ℕ := Nat.log L (2 ^ b)

/-- Ring on auxiliary wires. -/
abbrev R := ZMod (L ^ depth L b)

abbrev Wire (I : Type) := I → R L b

/-- Wire subgroup. -/
abbrev Port (I : Type) := Submodule (R L b) (Wire L b I)

/-- Auxiliary labels, dual doubled (for complex use). -/
abbrev Label (I : Type) := I → R L b × R L b

lemma pow_depth_le : L ^ depth L b ≤ 2 ^ b :=
  Nat.pow_log_le_self L (by positivity)

lemma lt_pow_depth_mul [Fact L.Prime] : 2 ^ b < L ^ depth L b * L := by
  rw [← pow_succ]
  exact Nat.lt_pow_succ_log_self (Fact.out (p := L.Prime)).one_lt _

lemma depth_le [Fact L.Prime] : depth L b ≤ b := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  exact (Nat.pow_le_pow_left (Fact.out (p := L.Prime)).two_le _).trans (pow_depth_le L b)

lemma card_wire (I : Type) [Finite I] :
    Nat.card (Wire L b I) = (L ^ depth L b) ^ Nat.card I := by
  rw [Nat.card_fun, Nat.card_zmod]

lemma card_label (I : Type) [Finite I] :
    Nat.card (Label L b I) = Nat.card (Wire L b I) ^ 2 := by
  rw [Nat.card_fun, Nat.card_prod, mul_pow, sq, Nat.card_fun]

end OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels
