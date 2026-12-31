module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Large.Classifies
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.StandardCanvas
import OAI.NumberTheory.Langlands.FundamentalCurve.Large.Universal
import OAI.NumberTheory.Langlands.FundamentalCurve.Large.HasNet.Chart
import OAI.NumberTheory.Langlands.FundamentalCurve.Large.HasNet.Deck

/-!
# Supplement also applies at standard span nodes
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Large

open Sites Standard TopologicalSpace

variable {k : Type} [Field k] (C : Canvas k) (i : Shape.Timed)
variable {K : Type} [Group K] [TopologicalSpace K]

/-- Direct upgrade adapter e.g. for fc:standard:torsor (apply to the
small-coefficient Universal at the right-hand node). -/
theorem span_node {T : TransLaw (C.span.obj i) K} (u : Universal T)
    (G : Type 1) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MetrizableSpace G] : Classifies T G :=
  classifies (HasNet.quot (C.deck i).deck (HasNet.chart _)) u

end OAI.NumberTheory.Langlands.FundamentalCurve.Large
