module

import OAI.NumberTheory.Langlands.RFClosure
import OAI.NumberTheory.Langlands.Probe.Closure
public import OAI.NumberTheory.Langlands.LatticeModifications.Awl
import OAI.NumberTheory.Langlands.LatticeModifications.HemCouplet
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.WovenClosure
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Paint

/-!
# Activation at a tie

Through tester boundary closure.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

theorem AwlLaw.proved : AwlLaw := by
  have := Dust.chartKit
  have := PIT.Forge.DialLaw.proved
  have := PIT.tintLaw
  have := DayLaw.proved
  have := haveCanvasLaw
  have := haveCastLaw
  have := Test.rfLaw
  exact AwlLaw.of

end OAI.NumberTheory.Langlands.LatticeModifications
