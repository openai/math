module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Stores.Supplies
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.TicketLaw

import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Dock.Fit
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Dock.Up.BoardS
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Dock.Up.BoardT

import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Dock.Aloft.FlyS
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Dock.Aloft.FlyT

/-! Ticket proofs. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission Tube Antennas Gear
open _root_.CategoryTheory

open scoped Stores

theorem tickets [Stores] : TicketLaw where
  own H Ω := {
    S := Dock.ownS H Ω
    T := Dock.ownT H Ω
    fitting H' grow := Dock.fit H H' grow Ω
  }
  fly _ _ f Ω := fun e =>
    ⟨_, Dock.Aloft.moon f e, rfl, Dock.Aloft.flyS f Ω e, Dock.Aloft.flyT f Ω e⟩
  board _ _ b Ω := fun e =>
    ⟨_, Dock.Up.moon b e, rfl, Dock.Up.boardS b Ω e, Dock.Up.boardT b Ω e⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight
