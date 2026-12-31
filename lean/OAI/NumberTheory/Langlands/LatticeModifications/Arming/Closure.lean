module

public import OAI.NumberTheory.Langlands.LatticeModifications.Arming.Faster
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Open
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Payroll

import OAI.NumberTheory.Langlands.LatticeModifications.Arming.Family
import OAI.NumberTheory.Langlands.LatticeModifications.Arming.Actors
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.PrizeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Weather
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.CoreLaw.CoreClosure
import OAI.NumberTheory.Langlands.LatticeModifications.ZenithLaw.CloseNoon
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.BiasClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Morning.MorningClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Tocsin.Alarm.AlarmClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Beacon.BeaconClosure
import OAI.NumberTheory.Langlands.Law.CoreClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Vista.VistaPrep

/-! Regime for faster systems. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Arming

set_option autoImplicit false
open DG Solo _root_.Filter

public theorem faster [DayKit] [Reamp.{0}] [Db.Law] :
    ∀ᶠ t in Day.daytime, ∀ [Payroll t.W] {I : Type} {U : UFrame I}
      {H : Plaza.Station t.W U},
      H.Site t.d t.r → Faster H.p H.F ∧ Faster H.p H.G := by
  have := ZenithLaw.proved
  have := haveCastLaw
  have := haveCanvasLaw
  have := Pair.Illum.CoreLaw.proved
  filter_upwards [Plaza.prize, lace, weather] with t prize laws wd
  intro _ I U H h
  have := wd.1
  have := Morning.proved t.W
  have := Tocsin.Alarm.proved t.W
  have p := actors (P := H.p) h.attained (Tocsin.Alarm.external H.p)
    (Pair.Illum.Beacon.proved _)
  have earn (F) (side : F = H.F ∨ F = H.G) : Faster H.p F := by
    obtain ⟨_, k, _, b⟩ := Plaza.Vista.brief prize h side
    refine family h.viable.duty.toAwake p b.ne b.sub b.slots ?_
    intro J V q fit c
    obtain ⟨_, _, _, _, far⟩ := Plaza.exists_branch V
    exact (laws.rank b c far fit).nominal k
  exact ⟨earn _ (.inl rfl), earn _ (.inr rfl)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Arming
