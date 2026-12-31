module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Elevator
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Lifts
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.ElevatorGeometry.Geometry
import OAI.NumberTheory.Langlands.GaloisReciprocity.SocketAPI.SocketClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.RawAPI.RawFinal
import OAI.NumberTheory.Langlands.GaloisReciprocity.CameraAPI.CameraFinal
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.PeelAPI.PeelClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.PureClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.TensionAPI.TensionFinal
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue.Ascent

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC

open GaloisReciprocity

public theorem elevator [PeriodRings] (h : Rotor.Lifts ElevatorGeometry) :
    Elevator := by
  have := SocketAPI.proved
  have := Seat.RawAPI.proved
  have := CameraAPI.proved
  have := Seat.PeelAPI.proved
  have := Seat.DeficitAPI.proved
  have := Seat.ResponseAPI.proved
  have := TensionAPI.proved
  exact Glue.ascent h

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC
