module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.CentralShift
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.Construction
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.HermiteBounds

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central

public theorem shiftBound : ShiftBound :=
  of_hermite AlgebraicTransport.Hermite.interpolationBound

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
