module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Atmosphere
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Reduction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StationClosure

/-! Field target. -/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky

open ArithmeticIntersections

theorem field_theorem : FieldTarget := by
  exact field_reduction Packet.Station.stabilization_station

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
