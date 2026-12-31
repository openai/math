module

public import OAI.NumberTheory.Langlands.LatticeModifications.Outskirt.Agency
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time

import OAI.NumberTheory.Langlands.LatticeModifications.Outskirt.AgencyProofCore
import OAI.NumberTheory.Langlands.LatticeModifications.Silk
import OAI.NumberTheory.Langlands.LatticeModifications.Day.Ambassador
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.PrintedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.WovenClosure

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Outskirt

open scoped AG.Concrete Concrete

theorem dayAgency [DayKit] [Reamp.{0}] (t : Day) : Agency t.W := by
  let := Dust.chartKit
  let := Lander.printedKit
  let := t.airport
  apply agency_of_capital
  intro P
  -- As in ../Solo/Pulp/Teller, Pulp.capital
  have s := (t.W.silk_actual _ _).of_emb P.turn
  have k := (s.keyed P.seat.dress).key
  exact ⟨t.W.foundryReady, t.W.official, s.conductive _, k.shiny.toStaffed,
    Lander.PrintedKit.written k.shiny.toReady⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Outskirt
