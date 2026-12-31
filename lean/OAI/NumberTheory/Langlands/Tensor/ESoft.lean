module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

/-! # Soft sum including both infinities -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Tensor

def esoft {ι : Type*} (w : ℝ) (f : ι → EReal) : EReal :=
  if 0 < w then w * ENNReal.log (∑' i, EReal.exp (f i / w))
  else ⨆ i, f i

end OAI.NumberTheory.Langlands.Tensor
