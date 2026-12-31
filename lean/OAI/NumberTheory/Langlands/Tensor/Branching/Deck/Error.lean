module

public import OAI.NumberTheory.Langlands.Tensor.Branching.Twist
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Sparsity cost -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Branching.Deck

variable {ι : Type} (d : Deck ι)

def mass : ℝ := Fintype.card d.P

theorem mass_nonneg : 0 ≤ d.mass := by unfold mass; positivity

variable [Fintype ι]

def err : ℝ :=
  Real.log (Fintype.card d.Letter) +
  Fintype.card ι * Fintype.card d.B * Real.log (d.length+1)

theorem log_le_err : Real.log (Fintype.card d.Letter) ≤ d.err := by
  unfold err
  have : 0 ≤ Real.log (d.length+1) := Real.log_nonneg (by simp)
  exact le_add_of_nonneg_right (by positivity)

theorem err_nonneg : 0 ≤ d.err :=
  (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α:=d.Letter))).trans d.log_le_err

end OAI.NumberTheory.Langlands.Tensor.Branching.Deck
