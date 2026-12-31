module

public import OAI.NumberTheory.Langlands.LMS.Tits
import OAI.NumberTheory.Langlands.LMS.RaysAgg.RayProof

/-!
# Closures for aggregation Tits API
-/

public section

namespace OAI.NumberTheory.Langlands.LMS

open MeasureTheory Filter

universe u v

instance haveTitsDisintegration : HaveTitsDisintegration.{u,v} :=
  ⟨fun d T l => RaysAgg.existence d T l⟩

end OAI.NumberTheory.Langlands.LMS
