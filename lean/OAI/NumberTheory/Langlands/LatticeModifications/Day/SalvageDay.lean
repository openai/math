module

public import OAI.NumberTheory.Langlands.LatticeModifications.SalvageLease
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Emblem
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Resolution
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Warranty

import OAI.NumberTheory.Langlands.LatticeModifications.MultiplexDay
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Warranty.ClearSkies
import OAI.NumberTheory.Langlands.LatticeModifications.SalvageReceipt
import OAI.NumberTheory.Langlands.LatticeModifications.Recovery.FlightClose
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloseAlbum
import OAI.NumberTheory.Langlands.LatticeModifications.Author.ClosePrint
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.LatticeModifications.CloseTill
import OAI.NumberTheory.Langlands.LatticeModifications.Author.Closure.LinkClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.RateClosure

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.Filter
open scoped AG.Concrete Concrete

theorem Day.salvage [DayKit] :
    ∀ᶠ t in Day.daytime, ∀ p, t.S.Strong p →
      ∀ e (l : t.S.Scope p)
        (h : (t.W.act p e).Warranty t.W.shop l (t.W.fleet p)),
        h.tape.Salvage (t.W.fleet p) (t.c.emblem l) := by
  have := Author.Closure.linkKit
  have := Author.printLaw
  have := DayLaw.proved
  have := Recovery.flightLaw
  have := Emission.haveAlbumLaw
  have := Lab.BookLaw.proved
  have := sealLaw
  have := tillLaw
  have := Price.InitialAPI.proved
  have := Collapse.rateTheorem
  filter_upwards [Day.producer] with t ht p hp e l h
  exact (ht p hp e l h).salvage h.clearSkies

end OAI.NumberTheory.Langlands.LatticeModifications
