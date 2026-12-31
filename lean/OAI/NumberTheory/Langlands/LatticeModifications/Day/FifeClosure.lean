module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fare
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.Fife.Play
import OAI.NumberTheory.Langlands.LatticeModifications.KH.Permit.KioskClosure
import OAI.NumberTheory.Langlands.LatticeModifications.SprintClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Podium.CoreClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Stitch
import OAI.NumberTheory.Langlands.LatticeModifications.Day.Permit
import OAI.NumberTheory.Langlands.LatticeModifications.Day.AtriumDay
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Weather

/-! # Point price law in daytime -/

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped AG.Concrete Concrete

public theorem Day.tune [DayKit] [Reamp.{0}] :
    ∀ᶠ t in Day.daytime, FifeTune t.W t.d := by
  let := cableKit
  let := sprintKit
  filter_upwards [Solo.weather, Day.ecology, Day.permit] with t both eco p
  let := both.1
  refine Fife.tunes (c := t.c) t.hd (Podium.core t.W) fun P => ?_
  have k := p P.p P.strong P.e P.l (eco.warranty P.p P.strong P.e P.l)
  exact ⟨_, k, k.coat⟩

end OAI.NumberTheory.Langlands.LatticeModifications
