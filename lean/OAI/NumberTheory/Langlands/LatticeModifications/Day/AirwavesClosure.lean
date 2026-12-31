module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Notary.Telephony.Pager
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Advert

import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.AirwavesTransmit
import OAI.NumberTheory.Langlands.LatticeModifications.Point.Iceberg
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.SkateClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.StaffClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseBox.FeetClosure
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.LatticeModifications.Day.AtriumDay
import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Ecology.Green
import OAI.NumberTheory.Langlands.LatticeModifications.Day.CoolClosure

/-! Both green-beacon and good-outpost service through the day. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open Point _root_.Filter
open scoped AG.Concrete Concrete

variable [DayKit]

theorem airwaves : ∀ᶠ t in Day.daytime, Airwaves t.W.Green := by
  filter_upwards [Day.ecology, Day.hostess] with t y host
  apply t.W.transmit t.hd (fun h => y.income_variable h) (fun h => host _ _ h)
  intro _ _ _ a b left right pair staff
  exact Antenna.Chalet.season (c := a.berg) (Closure.warm left right pair)
    (Antenna.chill staff (Closure.skaters left right pair))
    (CloseBox.covers _) a.s.cove_reads

theorem telephony : ∀ᶠ t in Day.daytime, Notary.Telephony t.W.good := by
  filter_upwards [airwaves] with t h
  exact ⟨_,h,fun _ _ _ g => g.green _⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Day
