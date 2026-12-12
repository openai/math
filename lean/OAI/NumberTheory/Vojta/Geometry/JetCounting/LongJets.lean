module

public import OAI.NumberTheory.Vojta.Geometry.JetCounting.UniformConcentration
import OAI.NumberTheory.Vojta.Geometry.JetCounting.SimplexConcentration
import OAI.NumberTheory.Vojta.Geometry.JetCounting.DimensionEstimate

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

public theorem long_jets' : LongJets' := of_concentration concentration

public theorem long_jets : LongJets := long_jets'.weaken

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
