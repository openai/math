module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cambist.Changegear
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Prelude

/-!
# Capacity crossing via the endpoint criterion
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cambist

open Set

open Wall Supply PIT Cuisine Mandate Sleeve

/-- Policy wage in a valid chamber pays for crossings. -/
def Halo : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {P : Site l y} {I : Type} {M : Machine I}
    [HaveLocale] [Serre.Available.{0}]
    {H : Head P} {q : Policy H} {e : Book H} {W : ℝ} {Ω : Worth.Mask S}
    {o : Round e.spindle Ω} {r : Cab M P} {a : Staff M} {c : Census},
    e.Posted q W → o.j.Wages r c a → Crossed q o r a

end OAI.NumberTheory.Langlands.LatticeModifications.Cambist
