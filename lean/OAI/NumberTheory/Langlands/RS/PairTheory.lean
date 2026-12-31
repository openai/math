module

public import OAI.NumberTheory.Langlands.RS.PairAPI
import OAI.NumberTheory.Langlands.RS.Endgame
import OAI.NumberTheory.Langlands.RS.Bridges
import OAI.RepresentationTheory.Langlands.NonarchAdmissibilityClosure
import OAI.NumberTheory.Langlands.BZ.ClassificationClosure
import OAI.NumberTheory.Langlands.ArchGL.Correspondence
import OAI.NumberTheory.Langlands.ArchGL.GammaComparison
import OAI.NumberTheory.Langlands.ArchGL.Genericity
import OAI.NumberTheory.Langlands.FiniteRS.PairClosure
import OAI.NumberTheory.Langlands.Satake.ClassifyClosure

/-! Closure: PairTheory. -/

public section

namespace OAI.NumberTheory.Langlands.RS

open RepresentationTheory.Langlands

variable (F : Type) [Field F] [NumberField F]

theorem havePairTheory : PairTheory F := by
  have : ShiftBridge := shiftBridge
  have : ArchGL.Correspondence := ArchGL.haveCorrespondence
  have : ArchGL.GammaComparison := ArchGL.haveGammaComparison
  have : ArchGL.Genericity := ArchGL.haveGenericity
  have : FiniteRS.PairTheory := FiniteRS.pairTheory
  have : Satake.Classify := Satake.classify
  have : HasNonarchAdmissibility := hasNonarchAdmissibility
  have : BZBridge := bzBridge
  have : BZ.AllClassification := BZ.classification
  exact pairTheory (discriminantLaw F)

end OAI.NumberTheory.Langlands.RS
