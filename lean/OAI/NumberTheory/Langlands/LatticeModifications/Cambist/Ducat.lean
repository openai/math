module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cambist.Changegear
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Prelude
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Bolster

/-!
# Policy series issuing capacity
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cambist

open Set

open Wall Supply PIT Cuisine Mandate Filter Sleeve
open scoped Flume

/-- For a specific crossing via subplaque the policy can issue another series
of Books—still the original plaques—which will deliver the capacity estimate.
Thus the capacity hypothesis of the booster is financed separately
from the simultaneous pose and wage estimates for the original series.
-/
def Ducat : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {P : Site l y} {I : Type} {M : Machine I}
    [Flume] [HaveLocale] [Serre.Available.{0}]
    {H : Head P} {q : Policy H}
    {r : Cab M P} {a : Staff M} {J : UFrame ℕ}
    {c : Census} {g : Sovereign},
    q.Signed → q.Aglow → J.f ≤ atTop →
    (∀ j : Jubilee P, j.H = H → j.Valid c g →
      j.Wages r c a ∧ Ribbon.Fiat.Activated j r a) →
    ∀ {Ω b x u u' δ}, q.letAt b x u → q.letAt (!b) x u' →
      q.allow b x u u' Ω δ →
        (¬Thick Ω → 0 ≤ δ) ∧ (Thick Ω → ∃ e, Series e q r.W ∧
          (q.boost e).Capped J c g q.j (press r a) Ω b x u u' δ)

end OAI.NumberTheory.Langlands.LatticeModifications.Cambist
