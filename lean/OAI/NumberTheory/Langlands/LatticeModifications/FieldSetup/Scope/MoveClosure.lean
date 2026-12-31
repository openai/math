module

public import OAI.NumberTheory.Langlands.LatticeModifications.Native
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.MastClosure

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes}


public theorem escapeAPI (l : S.Scope p) : EscapeAPI l := by
  exact (sailing l).1

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
