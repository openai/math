module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cambist.Floor
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.Cambist.Blueprint
import OAI.NumberTheory.Langlands.LatticeModifications.Cambist.DucatClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Cambist.RepriceClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Persona.CareerClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.FortDay
import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.ImprimaturClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Gold.JewelerClosure
import OAI.NumberTheory.Langlands.LatticeModifications.EagleClosure
import OAI.NumberTheory.Langlands.LatticeModifications.SpringClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.MorayClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.MailDay
import OAI.NumberTheory.Langlands.LatticeModifications.Ribbon.Fiat.ActivateClosure

/-!
# Issuing booth previews at actual grounds

Ground closure.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cambist

open _root_.Filter
open scoped AG.Concrete Concrete
open scoped Wall.OnPeak

public theorem floors [DayKit] :
    ∀ᶠ t in Day.daytime, Floor t.W t.r t.d := by
  let := springAPI
  let := Persona.careerLaw
  let := Sleeve.imprimatur
  let := repriceKit
  have glory : Glory := by
    intro K _ _ S p l y P I M _ _ j r a c waters usable wages
    let := Ribbon.Fiat.actAPI
    exact ⟨Ribbon.Fiat.ActAPI.activate waters usable wages, Gold.jeweler wages⟩
  obtain ⟨g, imperial⟩ := exists_sovereign
  filter_upwards [Day.port, Day.fortified, Day.mail] with t port fort m
  refine present glory ducat ⟨t.c,g⟩ imperial.headwaters ?_
  intro A h
  exact ⟨(port A).ignition.fuel, fort _ A.strong _ _ h, m _ A.strong _ _ h _ imperial⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cambist
