module

public import OAI.NumberTheory.Langlands.LatticeModifications.Census
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quorum

/-! Link approved crowns to a given reservoir at the canonical trace. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

/-- Census taps this reservoir. -/
structure FlowsInto (r : Reservoir) (c : Census) : Prop where
  le {R : Roster} (S : Shape R) : r.min S ≤ c.min S
  accept {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} {I : Type} [Fintype I] [DecidableEq I] {g : Rise l I}
    {D : Diadem g} {k : Crown D} : c.accept k → r.accept (l.trace I) k.epoch

end OAI.NumberTheory.Langlands.LatticeModifications
