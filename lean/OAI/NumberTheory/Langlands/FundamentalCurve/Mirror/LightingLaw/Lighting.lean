module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Lit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Survey
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Letterpress.Letters
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Letterpress.MomentLeaf

/-! Marker criterion proved. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
open ED Code Torsion

variable [Phases] [Division] [TorsionData]
variable [PhaseLaws] [UnaryLaws] [TorsionLaws] [Random.API] [SurveyLaw]

lemma LightingLaw.proved : LightingLaw where
  marks hc lit := by
    intro D _ _ _ _ _ _ z p e hl h
    exact Letterpress.stamp p e lit (Letterpress.weigh p hc h) hl h

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
