module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Word
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.GroupTheory.PGroup

/-!
# Size of the frame group: statement

*p-adic Schanuel* prose after the marking lemma; for any prime (also used
in *Arithmetic estimates* H.7).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds

open Matrix

/-- Frame group, length `n`. -/
abbrev Dip [Digit] (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) :=
  GL I (DigitRing n)

abbrev Dip.drop [Digit] (I : Type) [Fintype I] [DecidableEq I]
    {n m : ℕ} (h : m ≤ n) : Dip I n →* Dip I m :=
  GeneralLinearGroup.map (DigitRing.low h)

local notation "p" => Digit.val

structure DipFacts : Prop where
  card [Digit] (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) :
    Nat.card (Dip I n) ≤ p ^ (n * Fintype.card I ^ 2)
  surj [Digit] (I : Type) [Fintype I] [DecidableEq I] {n m : ℕ} (h : m ≤ n) :
    Function.Surjective (Dip.drop I h)
  ker [Digit] (I : Type) [Fintype I] [DecidableEq I] {n m : ℕ}
      (pos : 0 < m) (h : m ≤ n) :
    Nat.card (Dip.drop I h).ker = p ^ ((n - m) * Fintype.card I ^ 2)
  sub [Digit] (I : Type) [Fintype I] [DecidableEq I] {n m : ℕ}
      (pos : 0 < m) (h : m ≤ n) (H : Subgroup (Dip I n)) (hk : H ≤ (Dip.drop I h).ker) :
    Nat.card H ∣ p ^ ((n - m) * Fintype.card I ^ 2)
  ratio [Digit] (I : Type) [Fintype I] [DecidableEq I] {n m : ℕ}
      (pos : 0 < m) (h : m ≤ n) :
    Nat.card (Dip I n) = Nat.card (Dip I m) * p ^ ((n - m) * Fintype.card I ^ 2)
  group [Digit] (I : Type) [Fintype I] [DecidableEq I] {n m : ℕ}
      (pos : 0 < m) (h : m ≤ n) :
    IsPGroup p (Dip.drop I h).ker

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds
