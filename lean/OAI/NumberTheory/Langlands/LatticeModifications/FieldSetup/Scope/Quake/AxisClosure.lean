module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Axis
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Return
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Anvil.AnvilTurn

/-! Proofs of Axis and Return. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake

theorem axisAPI : AxisAPI := by
  intro _ _ _ _ _ _ q; exact Anvil.axis q


theorem back {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} (q : l.Quake) :
    q.Return := by
  exact Anvil.returns q

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake
