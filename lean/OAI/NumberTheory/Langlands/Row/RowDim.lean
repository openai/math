module

public import OAI.NumberTheory.Langlands.LMSRows
public import OAI.NumberTheory.Langlands.PosReal

/-! # Positive dimension -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Row

variable {C : Ac} [Tensor C] [Rows C]

def dimPos (A : Row C) : PosReal := ⟨A.dim, A.dim_pos⟩

@[simp] theorem coe_dimPos (A : Row C) : (A.dimPos : ℝ) = A.dim := rfl

end OAI.NumberTheory.Langlands.Row

