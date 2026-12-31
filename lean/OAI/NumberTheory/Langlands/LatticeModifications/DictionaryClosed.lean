module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dictionary
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.DictionaryProof

namespace OAI.NumberTheory.Langlands.LatticeModifications

public theorem haveDictionary : HaveDictionary := by
  exact ⟨fun l => l.makeDictionary⟩

end OAI.NumberTheory.Langlands.LatticeModifications
