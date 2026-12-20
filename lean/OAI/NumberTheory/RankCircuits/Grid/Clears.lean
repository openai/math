module
public import OAI.NumberTheory.RankCircuits.Square.Fields

/-! Internal clearing certificate. See Square/RowPrice. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.NF

open NSA

variable {k : NF} {I J : Obj}

@[internal] def Clears (A : k.mat I J) (b : k.K) (r : ℝˢ) : Prop :=
  ★(Clear A b r)

variable {A : k.mat I J} {b : k.K} {r : ℝˢ}

theorem Clears.ne (h : Clears A b r) : b ≠ 0 := by
  standardize with h
  exact h.ne

theorem Clears.whole (h : Clears A b r) : Whole b := by
  standardize with h
  exact h.whole

theorem Clears.integral (h : Clears A b r) : OK (b • A) := by
  standardize with h
  exact h.integral

theorem Clears.home (h : Clears A b r) : home b ≤ r := by
  standardize with h
  exact h.house

theorem Clears.ht (h : Clears A b r) : ht (b • A) ≤ r := by
  standardize with h
  exact h.row

theorem Clears.nonneg (h : Clears A b r) : 0 ≤ r := by
  standardize with h
  exact h.nonneg

theorem Clears.price (h : Clears A b r) : price A ≤ r := by
  standardize with h
  exact h.rowPrice_le


theorem Clears.mono (h : Clears A b r) {s : ℝˢ} (e : r ≤ s) : Clears A b s := by
  standardize with h e; exact h.mono e

theorem total_le_of_clears {P : Obj} [w : Nonempty P] {F : P ⟶ᵢ k.mat I J}
    (h : ∀ i, Clears (F i) b r) : total F ≤ r := by
  standardize with w h; exact commonPrice_le h

end OAI.NumberTheory.RankCircuits.Square.NF
