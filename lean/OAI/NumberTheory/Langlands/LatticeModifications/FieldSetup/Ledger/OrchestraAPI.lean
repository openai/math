module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger.Song
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Family
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Setup

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger

class OrchestraAPI : Prop where
  ready {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    (l : S.Scope p) : Orchestra l ∧ l.FamilyLaw
  pristine {F : Type} [Field F] [NumberField F] (g : _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.Config F) {p : Nat.Primes} :
    p ∉ g.S₀ → g.setup.Pristine p
  split {F : Type} [Field F] [NumberField F] (S : FieldSetup F) : S.IsW S.W

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger
