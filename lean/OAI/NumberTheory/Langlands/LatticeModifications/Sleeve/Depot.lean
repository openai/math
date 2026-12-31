module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Press.Edition
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reckon
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth

/-!
# Unary resources and year credentials for a printshop
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

open Mandate
open scoped _root_.Topology

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {P : Site l y}
    {I : Type} {M : Machine I}

open Cuisine
variable {r : Cab M P}

/-- Unary deposit guarantees. -/
structure Underwritten {r : Cab M P} {a : Bool} {H : Head P}
    (X : H.D.Rig) : Prop where
  low : (r.till H a X).deposit.orchard.dim ≤ S.clock.totalDim
  posted : (r.till H a X).deposit.Posted
  cashes : Cashes r.bare (r.till H a X).deposit
  licensed : (r.till H a X).deposit.teller.schedule.Licensed (r.station (P.side a))
    (H.counter a X).ledger.heading (r.till H a X).deposit.office
  rates : (r.till H a X).deposit.office.duo.Rates (r.station (P.side a))
    (H.counter a X).ledger.heading

variable [Serre.Available.{0}]

/-- Year unary kit. -/
structure Essentials (r : Cab M P) (c : Census) : Prop where
  good : P.Good
  solo : M.SoloSlot r.U
  calories : ∃ vol, Calories (r.station P.F) r.bare.lamp vol
  unary (a) : ∃ vol, Calories (r.station (P.side a)) r.bare.lamp vol ∧
    Salad (r.station (P.side a)) r.bare.lamp vol
  wealth : Wealth M
  reckon (a) : Reckons (r.station (P.side a)) r.lamp
  foot {H : Head P} : H.Good c → ∀ a X, Underwritten (r := r) (a := a) (H := H) X

/-- Year credentials at an aperture with a printshop. -/
structure Depot (c : Census) (g : Sovereign) (h : ℚ)
    (wash : Wash r.U r.lamp r.bare.lamp) (recipe : Recipe r.U r.bare.lamp (Worth.Mask S))
    {e : Staff M} (w : Printshop r e) : Prop where
  basics : Essentials r c
  cover (z : Worth.Mask S) : ∃ y, z ≤ y ∧ Thick y
  sat : wash.F.SaturatedEmbedding
  edition {j : Jubilee P} : j.Valid c g → (w j).Edition h wash recipe
