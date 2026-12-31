module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Supper
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Dividend
public import OAI.NumberTheory.Langlands.LatticeModifications.Emblem
public import OAI.NumberTheory.Langlands.LatticeModifications.Perennial
import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.SupperProof
import OAI.NumberTheory.Langlands.LatticeModifications.Census.Radiant.DividendProof
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.RadiantClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.CitrusClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseBox.ShelfClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.VitalClosure
import OAI.NumberTheory.Langlands.LatticeModifications.SailWide
import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.TollBridgeClosure
import OAI.NumberTheory.Langlands.BT.CAT

/-!
# Eventual station supper
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open _root_.Filter Wall FieldSetup.Scope
open scoped Concrete

theorem Day.supper [DayKit] :
    ∀ᶠ t in Day.daytime, ∀ p, t.S.Strong p → ∀ l : t.S.Scope p,
      (t.W.fleet p).Supper (Quake.InSeason (l := l)) := by
  let := Campaign.warrantLaw_supply.{0,0}
  filter_upwards [Day.eventually_r Reservoir.wellspring.fits,
      Day.eventually_r Closure.radiant] with t hf rad p hs l
  have rig : (t.W.fleet p).Rigorous := t.W.rigorous p
  have sw : (t.W.fleet p).SweepLaw.{0} := t.W.sweep p
  have vital : (t.W.fleet p).Vital.{0} l := Closure.vital rig sw hs l
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ valid fits has
  exact Fleet.supper rig (CloseBox.shelfLaw rig sw t.hd hs l)
    (rad.sailWide (Closure.citrus_basic _ hf.toFlows) vital) valid fits has

theorem Day.dividend [DayKit] :
    ∀ᶠ t in Day.daytime, ∀ p, t.S.Strong p → ∀ l : t.S.Scope p,
      (t.W.fleet p).Dividend Quake.InSeason (t.c.emblem l) := by
  let := Campaign.warrantLaw_supply.{0,0}
  filter_upwards [Day.eventually_r Closure.radiant] with t rad p hs l
  have rig : (t.W.fleet p).Rigorous := t.W.rigorous p
  have sw : (t.W.fleet p).SweepLaw.{0} := t.W.sweep p
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ valid fits has
  exact rad.dividend (Closure.vital rig sw hs l) (CloseBox.shelfLaw rig sw t.hd hs l)
    valid fits has

end OAI.NumberTheory.Langlands.LatticeModifications
