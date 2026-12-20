module

public import OAI.NumberTheory.ShaAV.Descent.Interfaces

-- Background geometry
import OAI.NumberTheory.ShaAV.Projectivize.Projectivize
import OAI.NumberTheory.ShaAV.Line.Cube
import OAI.NumberTheory.ShaAV.Line.StandardProof
import OAI.NumberTheory.ShaAV.Line.ReembedProof
import OAI.NumberTheory.ShaAV.Metric.Proof
import OAI.NumberTheory.ShaAV.Smooth.Discharge
import OAI.NumberTheory.ShaAV.NN.Proof
import OAI.NumberTheory.ShaAV.Disc.Proof
import OAI.NumberTheory.ShaAV.Torus.Instance
import OAI.NumberTheory.ShaAV.Line.ShiftProof

-- Arithmetic square contradiction, matrices, points
import OAI.NumberTheory.ShaAV.SF
import OAI.NumberTheory.ShaAV.MX
import OAI.NumberTheory.ShaAV.Seed.Assembly
import OAI.NumberTheory.ShaAV.Bridge

-- Reduction and transfer
import OAI.NumberTheory.ShaAV.Poincare.Reduction
import OAI.NumberTheory.ShaAV.Descent.Proof
import OAI.NumberTheory.ShaAV.Descent.MW


namespace SAV

attribute [local instance] PV.cubeLaw

/-- Finiteness (including after finite base change). -/
public theorem afterBaseChange : ShaFinite := by
  letI : ReembedKit := reembedKit AV.standard
  letI : ShiftLaw := shiftLaw
  letI : OAI.NumberTheory.ShaFiniteness.ArenaTheory := OAI.NumberTheory.ShaFiniteness.arenaTheory
  letI : MX.Theory := MX.theory
  letI : Approximation := stageTwo
  letI : NoSimpleBad := Bridge.noSimpleBad
  letI : NoBad := inferInstance
  exact inferInstance

public theorem main : Theorem1_2 :=
  @ShaFinite.theorem1_2 afterBaseChange

public theorem mordellWeil : MW := by
  letI : ReembedKit := reembedKit AV.standard
  exact inferInstance

end SAV
