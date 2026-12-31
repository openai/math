module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Landscape
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Mixing
import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.RulesClosure
import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.CivilClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Weather
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.WispyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.MesaSlimClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.WalkClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.UnionClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.CeremonyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.GapWalk.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.WovenClosure
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure

/-! # Activation for Landscape -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Solo Moray ArithmeticIntersections Arith Supply Wall Filigree AG AG.Space Emission _root_.Filter
set_option autoImplicit false

open scoped AG.Concrete LatticeModifications.Concrete

attribute [local instance]
  Oriel.receptionAPI GapWalk.law Dust.chartKit DayLaw.proved bareDepotLaw

theorem landscape [DayKit] [Reamp.{0}] :
    ∀ᶠ t in Day.daytime, ∀ [Payroll t.W], Landscape t.W t.d t.r t.c := by
  filter_upwards [rules, Solo.weather, Solo.payor, Solo.mesaSlim,
    Solo.walkPermit, Day.republic] with t base desk pay mesa permit state payroll
  let := desk.1
  exact {
    toRules := base
    straight s _ _ := straight s (base.regime s)
    regimeAt s _ _ _ _ th cov :=
      regimeAt s pay mesa (civic s) th cov permit (base.regime s) state
    mixed s _ _ _ _ th cov :=
      mixing s pay mesa (civic s) th cov permit (base.regime s) state
  }

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge
