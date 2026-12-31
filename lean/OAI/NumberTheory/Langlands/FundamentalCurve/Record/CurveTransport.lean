module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Record.RecordTransport
import OAI.NumberTheory.Langlands.FundamentalCurve.Record.Closure

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Record

/-- Fix one system of transport choices for each coefficient and row cardinal. -/
public noncomputable def transport (k : Type) [CommRing k] (κ : Cardinal) :
    Transport k κ :=
  @Ready.transport ready k _ κ

end OAI.NumberTheory.Langlands.FundamentalCurve.Record
