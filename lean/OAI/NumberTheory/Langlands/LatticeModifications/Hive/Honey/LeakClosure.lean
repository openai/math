module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey.Leak
public import OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey.RailLaw.Rail
import OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey.Join.RailProof
import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.ColumnLift
import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.ColumnRail
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Bill
import OAI.NumberTheory.Langlands.Fr.Long
import OAI.NumberTheory.Langlands.Fr.Valuation
import OAI.NumberTheory.Langlands.Fr.Span
import OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey.Leak.LeakProof
import OAI.NumberTheory.Langlands.LatticeModifications.BridgeClosed
import OAI.NumberTheory.Langlands.LatticeModifications.RepClosed
import OAI.NumberTheory.Langlands.LatticeModifications.HaveKinematics

/-!
# Closure of the shear column and fee calculation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey

theorem leakLaw : LeakLaw := by
  let := haveBridge
  let := haveRep
  let := haveKinematics
  exact Leak.proveLeak

theorem railLaw : RailLaw := by
  let := Rates.playAPI
  apply Join.prove
  intro p
  let := Fr.spanAPI p.val
  let := Fr.degreeAPI p.val
  refine ⟨fun y _ h => MeterTree.sink_columns y h, ?_⟩
  intro ι _ _ d x y h hd
  obtain ⟨_, le, like⟩ := MeterTree.lift_columns h hd
  rw [← (like x).degree hd]
  exact ⟨_, (like x).1.span.antisymm (like x).2.span, MeterTree.rail_columns le⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey
