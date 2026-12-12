module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.Lists
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.Existence
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.Transport
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Existence
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Obstruction
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.Exclusion

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction

public theorem listObstruction : ListObstruction :=
  combine Encoding.constantJetBound Central.shiftBound
    HorizontalPacket.robustPacketExistence TransportPrice.noTransport

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
