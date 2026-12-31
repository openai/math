module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Smooth.SmoothAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.WaveReady
public import OAI.NumberTheory.Langlands.PNT.PNTSharpChebotarev
import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift.Transport
import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift.Cyclo
import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift.Locus
import OAI.NumberTheory.Langlands.WeightMonodromy.LT.CP.HeightJoint
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Packets.PacketClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion.PairMobilityClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion.Walk
import OAI.NumberTheory.Langlands.Panel.EvalClosure
import OAI.NumberTheory.Langlands.Panel.PanelBookProof
import OAI.NumberTheory.Langlands.Panel.Session.SessionClosure
import OAI.NumberTheory.Langlands.Panel.Session.SessionFrameClosure
import OAI.ArithmeticGeometry.Langlands.SparseClosure
import OAI.NumberTheory.Langlands.Tile.CrossClosure
import OAI.NumberTheory.Langlands.RankLimit.ScoreRepOps
import OAI.NumberTheory.Langlands.ScoreCAT

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT

open ArithmeticGeometry.Langlands

attribute [local instance]
  Panel.evalAPI Panel.bookAPI Panel.Session.api Panel.Session.moves Panel.Session.frameAPI

private theorem geo : Shift.Geometry :=
  by
    have : Shift.Run.PileLimit := {
      zero c := c.lim.rep_zero
      add c _ _ _ _ hx hy := by simpa only [Score2.coneAdd_eq] using hx.add hy
    }
    exact @Shift.geometry _ _ _ _ _ _ (@CP.mirrors) (@RankMotion.pairMobility)

public theorem smoothRestr [PNT.SharpChebotarev] (h : Restr.RestrictionThm) : Smooth := by
  obtain ⟨_, pos, cross⟩ := Tile.cross_estimate.{0}
  exact Shift.smooth_of (Shift.staffing CP.linearRD)
    (Shift.scalarRate_of ⟨_, pos.le, cross⟩ <|
      Shift.absence (@geo) (Incidence.Packets.Smooth.packet h) RankMotion.walkTheorem sparsePadding)

public theorem smooth [WaveReady] [PNT.SharpChebotarev] : Smooth :=
  smoothRestr WaveReady.restrict

end OAI.NumberTheory.Langlands.WeightMonodromy.LT
