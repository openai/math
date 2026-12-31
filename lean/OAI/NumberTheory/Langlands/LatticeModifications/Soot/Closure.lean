module

public import OAI.NumberTheory.Langlands.LatticeModifications.Soot.Year
import OAI.NumberTheory.Langlands.LatticeModifications.Soot.Separation
import OAI.NumberTheory.Langlands.LatticeModifications.Soot.Flue
import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Close
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.WovenClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Mirror.Quote
import OAI.NumberTheory.Langlands.RotorKit

/-!
# Closure of Soot

YearLaw depends on Needle.Close.
-/


public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Soot

theorem SootKit.proved : SootKit := by
  exact @sootKit Mirror.mirrorKit semiRotorKit rotorKit Dust.chartKit

theorem YearLaw.proved : YearLaw := by
  exact @YearLaw.assemble Needle.law

end OAI.NumberTheory.Langlands.LatticeModifications.Soot
