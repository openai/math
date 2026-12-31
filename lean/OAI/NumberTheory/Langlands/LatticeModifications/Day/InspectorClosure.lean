module
public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Sage
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Garden
import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Printing
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.PrintedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.WovenClosure
import OAI.NumberTheory.Langlands.LatticeModifications.KH.Permit.ManacleClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.UnionClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Sleigh
import OAI.NumberTheory.Langlands.LatticeModifications.Day.FiligreeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.Permit
import OAI.NumberTheory.Langlands.LatticeModifications.Day.LoggiaClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.MorayClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.WagesClose
import OAI.NumberTheory.Langlands.LatticeModifications.KH.Permit.KioskClosure
import OAI.NumberTheory.Langlands.LatticeModifications.SprintClosure

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

theorem sage [DayKit] : ∀ᶠ t in daytime, Inspector.Sage t.W t.d t.r t.c := by
  have := Dust.chartKit
  have := Lander.printedKit
  have := Emolument.wagesLaw
  have := sprintKit
  filter_upwards [port,republic,permit,solarium,tradeRow] with t l r p sol table
  refine Inspector.Garden.sage ⟨l, r, ?_, fun _ _ => Inspector.press⟩
  intro A w
  have ok := p A.p A.strong A.e A.l w
  have good := t.W.good_o _ A.e A.strong A.l
  obtain ⟨⟨o, _⟩, pours, ab⟩ := table _ _ good
  exact ⟨Inspector.fares, t.hd, ok.warm, ok.wages, ok.activate, o.toShrine,
    ok.manacle, Filigree.treaty_balm sol.treaty good, pours, ab⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Day
