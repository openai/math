module

public import OAI.NumberTheory.ShaFiniteness.Tape.Kit
import OAI.NumberTheory.ShaFiniteness.Tape.Register.Construction
import OAI.NumberTheory.ShaFiniteness.Tape.Register.Color
import OAI.NumberTheory.ShaFiniteness.Bundle.StagePortal.Construction

namespace OAI.NumberTheory.ShaFiniteness

open scoped Tape.Proof

public theorem Square.Patch.pad {D : Script} {S : Square D} (P : S.Patch) :
    ∃ t : Tape S, t.patch = P ∧ t.Register ∧ t.Low ∧ t.Colors := by
  obtain ⟨t,e,h,k⟩ := Tape.Builder.register P
  exact ⟨t,e,h,k,t.colors⟩

end OAI.NumberTheory.ShaFiniteness
