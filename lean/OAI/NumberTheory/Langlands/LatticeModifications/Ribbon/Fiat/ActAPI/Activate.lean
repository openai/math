module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ribbon.Fiat.Public
public import OAI.NumberTheory.Langlands.LatticeModifications.Headwaters
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Prelude

/-!
# Ribbon Era activation API

Sufficient inputs to obtain both Rail outputs of Sleeve:
a payroll and the validity license. This does not involve Gala activation.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ribbon

open Peak PIT Wall Supply Mandate Sleeve
open AG _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab
open scoped Flume
open LongBridge Lighthouse Rees

namespace Fiat

set_option autoImplicit false

class ActAPI : Prop where
  activate
    {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {P : Site l y}
    {I : Type} {M : Machine I}
    [Flume]
    [Serre.Available.{0}]
    {j : Jubilee P} {r : Cab M P} {a : Staff M} {c} :
    j.σ.Waters → j.H.D.A.Usable → j.Wages r c a → Activated j r a

end Fiat
end OAI.NumberTheory.Langlands.LatticeModifications.Ribbon
