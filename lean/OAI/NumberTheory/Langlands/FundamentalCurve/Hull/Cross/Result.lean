module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Cross.Release

/-!
# Completion of local star geometry
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Cross

open ED ED.Torsion ED.Code
open Mirror Spindle
open scoped Ac Space Matrix

lemma geoAPI [Division] [Division.Laws] [TorsionData] [Phases] [TorsionLaws]
    [UnaryLaws] [PhaseLaws] [MatchingLaw] [StarLaw] : GeoAPI where
  pre := preResult
  mkSeal h := h.release

end OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Cross
