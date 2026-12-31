module

public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.ProtractorClosure
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.RegisterLeaf
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.HingeRelay
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Soundings
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Stable.Invariance
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.RegisterProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.RelayProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Fiducial
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.ClosureStagger
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Bed
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.OrbitClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.VClosure
import OAI.NumberTheory.Langlands.LatticeModifications.J.Proof
import OAI.NumberTheory.Langlands.AG.ChartedClosure

/-! Individual cost formula and unit calibration, jointly with Protractor. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
open scoped AG.Concrete Concrete

public theorem calibrated_cost {R : Roster} (S : Shape R) :
    Soundings S ∧ Stable S ∧ Registered S ∧ Relay S ∧ S.Protractor := by
  have := J.allValid
  have := S.bedAPI_closed
  obtain ⟨ap, _, sd⟩ := (fiducial S).2.2.2.2
  have st := (stagger_closed S).2
  obtain ⟨_, p⟩ := Concrete.protractor S
  exact ⟨sd, st, registered sd st, relay sd ap, p⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
