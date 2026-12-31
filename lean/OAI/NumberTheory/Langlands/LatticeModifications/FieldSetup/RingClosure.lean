module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ring
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Window
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Pins
import OAI.NumberTheory.Langlands.LatticeModifications.DictionaryClosed

/-! # Closure for ringing the posed shifts -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

theorem rings {F : Type} [Field F] [NumberField F] (S : FieldSetup F) :
    S.RingLaw := by
  have := haveDictionary
  exact @ringLaw _ _ _ S (fun _ l => l.pins)

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
