module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Rules
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.WispyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Weather
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.PrimerClosure
import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.CivilClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.UnionClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.MesaClosure
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.CeremonyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.BaseProof
import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Deploy

/-! # Era closure for trace laws -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Solo Moray ArithmeticIntersections Arith Supply Wall Filigree AG AG.Space Emission _root_.Filter
set_option autoImplicit false


open scoped AG.Concrete LatticeModifications.Concrete

attribute [local instance]
  DayLaw.proved Oriel.receptionAPI Lab.BookLaw.proved sealLaw

theorem rules [DayKit] [Reamp.{0}] :
    ∀ᶠ t in Day.daytime, ∀ [Payroll t.W], Rules t.W t.d t.r t.c := by
  filter_upwards [Solo.weather, primer, Solo.payor, Solo.mesa, Day.republic]
    with t desk p pay mesa state payroll
  let := desk.1
  exact {
    deployment := deployment pay.port
    action s := p.action s.P.toDonor
    proper s := p.proper s.P.toDonor
    regime s _ _ := regime s pay mesa (civic s) state
      (p.armoire s.P.toDonor s.ready.ordinary)
  }

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge
