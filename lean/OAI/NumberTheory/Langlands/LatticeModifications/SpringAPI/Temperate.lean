module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FieldOver.Spring
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Setting

/-!
# Temperance of classical sectors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

class SpringAPI : Prop where
  temperate {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} (l : S.Scope p) : l.field.Temperate

end OAI.NumberTheory.Langlands.LatticeModifications
