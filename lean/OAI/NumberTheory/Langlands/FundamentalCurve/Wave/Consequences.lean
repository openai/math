module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Laws
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.FieldLaws
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Realizes
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.AllTests

/-! Standalone consequences of wave laws: field formulas and trace on all tests. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wave

open TopologicalSpace

/-- Open subgroup formulas (§9). -/
class FieldAPI : Prop where
  fields (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [T2Space K] [CompactSpace K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K] [Wave K] [Laws K] : FieldLaws K

attribute [instance] FieldAPI.fields

/-- Trace on cylindrical tests (§48). -/
class TraceAPI : Prop where
  allTests {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [T2Space K] [CompactSpace K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K] [Wave K] [Laws K]
    (V : HilbRep (TimeGroup K)) [Realizes V] : AllTests V

attribute [instance] TraceAPI.allTests

end OAI.NumberTheory.Langlands.FundamentalCurve.Wave
