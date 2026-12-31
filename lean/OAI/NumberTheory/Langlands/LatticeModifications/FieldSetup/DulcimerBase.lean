module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Instrument
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Bow
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure

/-! The instrument law is available. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

theorem instrumentLaw {F : Type} [Field F] [NumberField F] (S : FieldSetup F) :
    S.InstrumentLaw := by
  have := haveKinematics'
  exact InstrumentLaw.sounds

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
