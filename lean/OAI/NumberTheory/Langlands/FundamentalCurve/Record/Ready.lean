module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Record.RecordTransport

/-!
# Choice of chart transport
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Record

class Ready : Prop where
  has (k : Type) [CommRing k] (κ : Cardinal.{0}) : Nonempty (Transport k κ)

noncomputable def Ready.transport [Ready] (k : Type) [CommRing k] (κ : Cardinal.{0}) :
    Transport k κ :=
  (Ready.has k κ).some

end OAI.NumberTheory.Langlands.FundamentalCurve.Record
