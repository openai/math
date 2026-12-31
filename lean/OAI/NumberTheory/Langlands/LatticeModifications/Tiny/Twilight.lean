module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Crescent
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Prelude

/-!
# Activating Crescent Moon
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

open Supply PIT Peak Wall Mandate

set_option autoImplicit false

class Twilight : Prop where
  crescent [Serre.Available.{0}] {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I : Type} {M : Machine I}
    {P : Site l y} {j : Jubilee P} {r : Cab M P} {a : Staff M} {c : Census} :
    (Iris.broadcast S c).Coverage → j.Wages r c a → j.L.Weak → Crescent j r a

end OAI.NumberTheory.Langlands.LatticeModifications.Tiny
