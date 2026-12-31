module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Project
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Result
import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.SamplingAPI.SamplingClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.BalanceProof

/-! Projection closure. -/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

public theorem projection : Projection := by
  exact @projection_step primeBalance Surface.SamplingAPI.proved

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
