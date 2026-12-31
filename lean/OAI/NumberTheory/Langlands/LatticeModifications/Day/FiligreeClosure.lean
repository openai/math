module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Quarters
public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Clerk
public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Pouring.Foundry
import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Crucible
import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.ClinicPlus
import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Street
import OAI.NumberTheory.Langlands.LatticeModifications.Day.Perennial
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.EstateClosure
import OAI.NumberTheory.Langlands.LatticeModifications.BridgeClosed
import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Sleigh
import OAI.NumberTheory.Langlands.LatticeModifications.Day.ArcadeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.LoggiaClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.SweepLaw.CyclonesClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Listen
import OAI.NumberTheory.Langlands.LatticeModifications.MatchProof
import OAI.NumberTheory.Langlands.LatticeModifications.Day.Kiosk
import OAI.NumberTheory.Langlands.LatticeModifications.Day.AtriumDay

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open Filigree _root_.Filter
open scoped AG.Concrete Concrete

variable [DayKit]

theorem bazaar :
    ∀ᶠ t in daytime, ∀ p (l : t.S.Scope p), Bazaar l t.r t.c := by
  let := haveBridge
  filter_upwards [census_basic] with t h p l
  exact Filigree.bazaar t.r.flowsInto_citrus h

theorem highTable :
    ∀ᶠ t in daytime, ∀ (o : Outpost t.W.bg) (l : t.S.Scope o.p),
      t.W.good o l →
      (KH.FinUp t.d o l ∧ Temperate o t.d (t.c.emblem l)) ∧
      (Oriel o t.d (t.c.emblem l) ∧ Moving o t.d (t.c.emblem l) ∧
        Bonded o t.d (t.c.emblem l)) ∧
      Pouring o t.d (t.c.emblem l) ∧ Abundant o t.d (t.c.emblem l) := by
  let := Capsule.beaconAPI.{0}
  let := Wall.matchAPI
  filter_upwards [solarium,patrician,kiosk,ecology] with t sol ptr up eco o l g
  have h := ski sol g (ptr _ _ g) (Fleet.SweepLaw.cyclones (t.W.sweep o.p) l)
  have c := h.clinic
  have win : KH.FinUp t.d o l := by
    cases g.2 with
    | mk p e => exact (up p g.1 e l (eco.warranty p g.1 e l)).finUp
  exact ⟨⟨win,c.temperate⟩, c.issue h.balm win, Filigree.mintPour win c.temperate c.abundant, c.abundant⟩

theorem tradeRow :
    ∀ᶠ t in daytime, ∀ (o : Outpost t.W.bg) (l : t.S.Scope o.p),
      t.W.good o l →
      (Oriel o t.d (t.c.emblem l) ∧ Moving o t.d (t.c.emblem l) ∧
        Bonded o t.d (t.c.emblem l)) ∧
      Pouring o t.d (t.c.emblem l) ∧ Abundant o t.d (t.c.emblem l) := by
  filter_upwards [highTable] with _ h _ _ g
  exact (h _ _ g).2

theorem oriel :
    ∀ᶠ t in daytime, ∀ (o : Outpost t.W.bg) (l : t.S.Scope o.p),
      t.W.good o l →
      Oriel o t.d (t.c.emblem l) ∧ Moving o t.d (t.c.emblem l) ∧
        Bonded o t.d (t.c.emblem l) := by
  filter_upwards [tradeRow] with _ row _ _ g
  exact (row _ _ g).1

theorem mintPour :
    ∀ᶠ t in daytime, ∀ (o : Outpost t.W.bg) (l : t.S.Scope o.p),
      t.W.good o l →
      Pouring o t.d (t.c.emblem l) := by
  filter_upwards [tradeRow] with _ row _ _ g
  exact (row _ _ g).2.1

end OAI.NumberTheory.Langlands.LatticeModifications.Day
