module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.LowSaleAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.ConcertLaw.ConcertLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.ScopeLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.OneMark
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Haul
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Span

/-! Supplies for the freight ticket and wool proofs. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open ArithmeticShtukas

open PIT Supply Filter
open scoped Ac

open Cuisine Emission Tube Antennas Gear
open _root_.CategoryTheory

/-- Supplies from prior principles (activation separate). -/
class Stores : Prop where
  tow : TowKit
  haul : Haul.Ready
  wind : Crosswind
  sale : Galley.LowSaleAPI
  concert : ConcertLaw
  scope : ScopeLaw
  mill : ∃ m : Kite.Mill, m.Wide

namespace Stores

attribute [scoped instance] tow haul wind sale concert scope ConcertLaw.horns ConcertLaw.pipes

end Stores

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight
