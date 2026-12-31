module

public import OAI.NumberTheory.Langlands.Moment
import OAI.NumberTheory.Langlands.Base.CollectionClosure
import OAI.NumberTheory.Langlands.Base.Rigidity.OrbitClosureRigidity

namespace OAI.NumberTheory.Langlands.FundamentalCurve

public theorem momentTheory : MomentTheory := by
  exact ⟨fun B _ => (Base.collected B).2 (Base.Rigidity.proved B)⟩

public theorem archTheory : ArchTheory := by
  let := momentTheory
  exact ⟨fun B _ => (MomentTheory.momentLaw B).toConjLaw⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
