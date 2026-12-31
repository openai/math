module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kitchen
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Dealer.HighGear

import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Kitchen.DriveTravel
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.DynoClosure

/-! # Wiring from kitchen to broadcast -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Persona.Kitchen
open Lander Author Mandate Iris Cuisine Quest
open Supply Stamen Filter
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p}
    {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Lander.Plate l E s}
    [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {V : Vox R p C} {x : Lander.Tape P V}
    [Serre.Available.{0}] [PIT.ShadeTools] {d : Dealer S}

public theorem travel {H} (h : x.Riancy H d) :
    x.Broadcast H d.highGear := by
  let := license
  intro I U b y a
  exact broadcast_drive h a

end OAI.NumberTheory.Langlands.LatticeModifications.Persona.Kitchen
