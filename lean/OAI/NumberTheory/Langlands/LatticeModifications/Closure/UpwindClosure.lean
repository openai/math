module

public import OAI.NumberTheory.Langlands.LatticeModifications.Updraft
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Mast.Rotor.Push
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.MastClosure
import OAI.NumberTheory.Langlands.LatticeModifications.MatchProof
import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TransitClosure

/-!
# Upwind for all strong scopes
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open FieldSetup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes}

theorem Closure.upwind (hs : S.Strong p) (l : S.Scope p) : l.Upwind := by
  have := Scope.mastAPI l
  have := Wall.matchAPI
  have := Gale.shuntingAPI
  intro _ _
  exact Scope.Mast.Rotor.upwind (l := l) hs

end OAI.NumberTheory.Langlands.LatticeModifications
