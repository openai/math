module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.SeatsSweep
import OAI.NumberTheory.Langlands.LatticeModifications.Spine

/-! # Encore and sweep for any headliner -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
open ArithmeticIntersections Arith

variable {F : Type} [Field F] [NumberField F]

public theorem sessions [HaveSun] [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
    {B : Base} [B.Valid] [SlopeTensor B.R]
    {P : PlaceTower} {K : LabelKit} {R : RateAtlas K} {f : Festival B P R}
    (h : f.Headliner) (S : FieldSetup F) : SeatsSweep f := by
  -- Get grouping instances for B.
  obtain ⟨V,rfl,_,_⟩ := Palace.exists_excellent S B P
  apply seatsSweep (S := S) h
  intro W _ hw
  obtain ⟨U,eq,hex⟩ := W.extend hw
  exact ⟨U.toAtrium,eq,inferInstance,inferInstance⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
