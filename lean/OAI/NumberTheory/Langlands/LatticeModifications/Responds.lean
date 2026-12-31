module

public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Standing
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Smoke
public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Homes

/-!
# Terminal posting conditions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

set_option autoImplicit false
open LatticeModifications Lander Author Clearance
open ArithmeticShtukas Latitude Mountain
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {V : Vox R p C} {x : Tape P V}
  {b : Album x U}

variable [Serre.Available.{0}]

open Iris DG Supply PIT Cache Sweep Probe
variable [MintLaw] [RoofLaw] [PricingAPI]

/-- Year (terminal) issuance of weather rights and eligibility. -/
structure Persona.Responds (a : Persona b y) (d : Iris.Dealer S) (D : Domain S.clock)
    (o : Thermo a.twin) (r : b.Streets) : Prop where
  right (τ : Mountain.Task (Worth.Mask S)) : τ.Priced S →
    o.Right (b.crew r) U a.m (a.grant τ) τ (o.card.meter D)
  alert (bid : Bid) (k : Knapsack) : Latitude.Contract d p D bid → k.Sound →
    o.Alert (b.crew r) U a.m a.grant D bid k (a.homes o (a.perch r k))

/-- Tape permission for terminal payouts to Weathered, Standing Persona years. -/
def Lander.Tape.TerminalAuth (x : Tape P V) (H : Fleet R p) (d : Iris.Dealer S) : Prop :=
  ∀ {I : Type} {U : UFrame I} {y} {b : Album x U}, b.H = H →
    ∀ (a : Persona b y) (D : Domain S.clock) (o : Thermo a.twin),
      a.Standing D o → ∀ r, a.Responds d D o r

end OAI.NumberTheory.Langlands.LatticeModifications
