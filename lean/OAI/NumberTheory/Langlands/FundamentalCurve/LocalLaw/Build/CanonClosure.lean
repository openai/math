module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Canon
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Ordinary
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Branch
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.CampActive
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Tape.AdaptAffine
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.FiniteBook

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

public theorem fromCanon : FromCanon := by
  intro D _ _ _ _ F
  obtain ⟨E,h⟩ := F.broker
  have ok := h.ordinary_full
  refine ⟨E,fun z => (h z).canonical,ok,h.contact,h.branched,adaptive_of_finite ?_⟩
  intro B _ rep t ht l p r prot
  let := Fintype.ofFinite B.I
  let T : Tape E B := ⟨rep,⟨t,ht⟩,Side.pick l p r,prot⟩
  exact Camp.comparison F T h (T.affine_mean ok)

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
