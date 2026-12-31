module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Voltage
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Resolution

/-! # Voltage increment identification -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake

class VoltageAPI : Prop where
  spec {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
      {l : S.Scope p} {q : l.Quake} :
    q.Open → ∀ x, q.AtVoltage x (q.vchg x)
  wraps {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
      {l : S.Scope p} {q : l.Quake} :
    q.Open → ∀ x, ∀ {i j}, q.shape.Adjacent i j → ∃ d, q.Wraps x i j d

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake

