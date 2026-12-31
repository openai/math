module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Prelude
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Capsule

/-!
# Activating a single chamber coupon

Given the chamber wages on **any** posting (not necessarily coming directly from
an active year), a Teller voucher-step in either slot gives
receipts (under packing, aperture and seating conditions).
A receipt involves payment on the mixed bourse and the demand=supply
KS test at the mixed aperture (peek `Coupon`, `Receipt`).
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sleeve

open PIT Supply
open Mandate

class PressLaw [Serre.Available.{0}] : Prop where
  coupon
    {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {P : Site l y}
    {I : Type} {M : Machine I} {j : Jubilee P} {r : Cab M P} {c : Census} {e : Staff M} :
    j.Wages r c e →
    Capsule (j.bourse r e) (j.duo r e) (Lighthouse.lease (j.envelope r e.z))
      (r.till j.H false j.X).deposit.teller.schedule
      (r.till j.H true j.Y).deposit.teller.schedule

end OAI.NumberTheory.Langlands.LatticeModifications.Sleeve
