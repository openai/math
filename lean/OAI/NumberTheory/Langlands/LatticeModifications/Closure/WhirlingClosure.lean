module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Whirl
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Whirling
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Pins
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.DictionaryClosed
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.MoveClosure
import OAI.NumberTheory.Langlands.LatticeModifications.MatchProof
import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TransitClosure

/-!
# Whirling for all strong scopes
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open FieldSetup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes}

theorem Closure.whirling (hs : S.Strong p) (l : S.Scope p) : l.Whirling := by
  have := Scope.escapeAPI l
  have := Wall.matchAPI
  have := Gale.shuntingAPI
  have := haveLocale
  have := haveDictionary
  intro _
  exact Scope.Rig.Rotor.whirling (l := l) hs l.pins

end OAI.NumberTheory.Langlands.LatticeModifications
