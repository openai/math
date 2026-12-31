module

public import OAI.NumberTheory.Langlands.WeightMonodromy.JordanEdge
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
public import OAI.NumberTheory.Langlands.Period.Closure
import OAI.NumberTheory.Langlands.LocalWD.Canonical.TheoryClosure
import OAI.NumberTheory.Langlands.PNT.Disc
import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Studio.Wrap
import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Studio.Service
import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label.LabelClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.ExtractClosure

namespace OAI.NumberTheory.Langlands.WeightMonodromy
open scoped Period.Canonical LocalWD.Canonical

public theorem edgeJordan : EdgeJordan := by
  have := PNT.discBound
  exact Jordan.Studio.edgeJordan ⟨Jordan.mixExtraction, Jordan.mixRank, Jordan.twoExtraction⟩
    (Jordan.Studio.service Jordan.Label.closure)

public theorem coinvar : Coinvar := by
  have := PNT.discBound
  exact Jordan.Studio.coinvar ⟨Jordan.mixExtraction, Jordan.mixRank, Jordan.twoExtraction⟩
    (Jordan.Studio.service Jordan.Label.closure)

end OAI.NumberTheory.Langlands.WeightMonodromy
