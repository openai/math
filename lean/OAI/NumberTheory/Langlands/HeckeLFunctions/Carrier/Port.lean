module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier.Harbor
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Detection.Multi
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.LevelMetering
import OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier.Betide
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagGraph

/-! Carrier heights for powers. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier

open ArithmeticIntersections Arith FundamentalCurve Forms Detection ED TopologicalSpace
open scoped Ac

local notation "lvl " t:max => topLevel t

variable {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]
  [SecondCountableTopology T.K]
  [Division] [HaveHeightSpectrum]
  [Algebra K0 B.k] [Points B.k] [Points.FramesAPI B.k]
  [(lvl T).Supply] [(lvl T).CoreScores] [(lvl T).HasToSt] [(lvl T).StableHeight]

public theorem port [Points.HeightAPI B.k] [Points.AccessAPI B.k]
    [T.WireTransition] [(lvl T).Stable] [T.ProductLaws]
    [SeparableSpace (lvl T).harmonic]
    {n} (hn : 0 < n)
    (pw : (dock (lvl T).harmonic).Power (lvl T).metering n)
    (an : (lvl T).metering.Anchors) (mv : (lvl T).metering.Moves) :
    Harbor (D := dock (lvl T).harmonic) (lvl T).metering (lvl T).stableEquiv n := by
  let L := lvl T
  have := pw.ready.studio.laws
  refine harbor hn pw L.wireStable an mv (fun _ _ => rfl)
    (gale _ id (fun _ => rfl) pw.ready.toValid L.wireStable ?_ ?_)
  · intro z X f h
    erw [view_graph, view_graph]
    exact (L.arrowTr_graph (X := X) (Y := X) (f := f) h z).symm
  · intro z R ρ σ hr e y
    change L.unStable (L.opMeter.v B.model σ y) =
      L.harmonic.pull z (L.unStable (L.opMeter.v B.model ρ y))
    rw [L.harmonic_pull, ← L.unStable_pull]
    exact congrArg _ (L.score.stPull_v z hr e y).symm

end OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier
