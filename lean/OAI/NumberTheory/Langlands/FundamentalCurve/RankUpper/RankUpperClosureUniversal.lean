module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper.RankUpperUniversal
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.ED.Division.UnaryPencil

import OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper.Numeric
import OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper.Moves

/-!
# Closure of UniversalAPI
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper

open ED

public theorem universalAPI [Division] [Division.Laws] [PencilExtension.{0}] [Division.UnaryPencil] :
    UniversalAPI := by
  let := numericAPI
  exact ⟨fun hs h => NumericAPI.rank_le catalog moves_catalog hs
    (fun x g => h x (catalog_test g))⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper
