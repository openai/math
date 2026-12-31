module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.FormalAPI
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.ScRec.FormalRoots
import OAI.NumberTheory.Langlands.LocalReciprocityClosure
import OAI.NumberTheory.Langlands.BZ.ClassificationClosure
import OAI.NumberTheory.Langlands.Satake.ClassifyClosure

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.ScRec

theorem formal (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] :
    Formal K := by
  have := localReciprocity
  have := Satake.classify
  have := BZ.classification K
  exact proveFormal

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.ScRec
