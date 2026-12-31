module

public import OAI.RepresentationTheory.Langlands.SCusp.Frequency
import OAI.RepresentationTheory.Langlands.SCusp.Hess.FrequencyProof
import OAI.NumberTheory.Langlands.FourierUltra
import OAI.NumberTheory.Langlands.FiniteRS.Closure
import OAI.NumberTheory.Langlands.BZ.GenericTheoryClosure

namespace OAI.RepresentationTheory.Langlands.SCusp

open NumberTheory.Langlands

public theorem frequency (K : Type) [NontriviallyNormedField K] [LocalFld K]
    [IsUltrametricDist K] : Frequency K := by
  let := borel K
  have : BorelSpace K := ⟨rfl⟩
  have rt := FiniteRS.theory
  have gt : BZ.GenericTheory K := BZ.genericTheory K
  exact Hess.frequency fun _ h _ hf => (AddCharacter.fourierVec_ultra h hf).1

end OAI.RepresentationTheory.Langlands.SCusp
