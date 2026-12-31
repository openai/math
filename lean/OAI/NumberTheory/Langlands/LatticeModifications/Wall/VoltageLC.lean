module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Voltage
public import OAI.AlgebraicGeometry.Langlands.BerkMap
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Interface: voltages are locally constant
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AlgebraicGeometry.Langlands

open scoped Berk

class VoltageLC : Prop where
  locallyConstant {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}
      {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
      [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
      (x : C.Path A) (i : S.Panel) : IsLocallyConstant (x.voltage i)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
