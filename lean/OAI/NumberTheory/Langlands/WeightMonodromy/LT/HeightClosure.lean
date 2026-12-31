module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Height.HeightAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.WaveReady
public import OAI.NumberTheory.Langlands.PNT.PNTSharpChebotarev
import OAI.NumberTheory.Langlands.GaloisReciprocity.Towline.Moored

/-! Height closure relative to restriction and sharp Chebotarev. -/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT

open GaloisReciprocity

public theorem heightRestr [PNT.SharpChebotarev] (h : Restr.RestrictionThm) : Height := by
  exact (Towline.pair h).1

public theorem height [WaveReady] [PNT.SharpChebotarev] : Height :=
  heightRestr WaveReady.restrict

end OAI.NumberTheory.Langlands.WeightMonodromy.LT
