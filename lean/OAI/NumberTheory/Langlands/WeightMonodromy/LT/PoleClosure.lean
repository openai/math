module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Windows
public import OAI.NumberTheory.Langlands.WeightMonodromy.Trace.PoweredAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.WaveReady
public import OAI.NumberTheory.Langlands.DiscriminantBound
import OAI.NumberTheory.Langlands.WeightMonodromy.Vertical.Glue
import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Detection
import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Powered
import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Machine
import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Frames
import OAI.NumberTheory.Langlands.Panel.EvalClosure
import OAI.NumberTheory.Langlands.Panel.PanelBookProof
import OAI.ArithmeticGeometry.Langlands.PairStairClosure
import OAI.ArithmeticGeometry.Langlands.SparseClosure
import OAI.NumberTheory.Langlands.Tile.CrossClosure
import OAI.ArithmeticGeometry.Langlands.WeilHeightClosure

/-! Closure relative to vertical separators. -/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT

open ArithmeticGeometry.Langlands

variable [WaveReady] [PNT.DiscBound]

attribute [local instance]
  Panel.evalAPI Panel.bookAPI Panel.copyAPI pairStair weilHeightFacts

private theorem detector : Detector :=
  by
    obtain ⟨_, hc, cross⟩ := Tile.cross_estimate.{0}
    refine detector_of ?_ sparsePadding ⟨_, hc.le, cross⟩
      (Vertical.spreadAPI_of WaveReady.restrict WaveReady.incidence)
    intro _ _ _ _ _ _ _ _ _ _ c R k
    obtain ⟨_, h⟩ := framesRule c R k
    exact ⟨_, h.single⟩

public theorem detection : Detection := by
  exact detector.detection

public theorem powered : Trace.Powered := by
  exact detector.powered

public theorem pole : Pole := detection.pole

end OAI.NumberTheory.Langlands.WeightMonodromy.LT
