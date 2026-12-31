module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Sings
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Topspin

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Wall.WT
open AG Space Mint Lamp Canal Ordnance Lab

variable {R : Roster} [Subsingleton R.I]
    [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    [Crossing R.p R.k R.n R.E] [ReelBase R] [ReelLegend R]

/-- Shared activations for `swing_accord`, `roll_accord`, and occurrence.
Usage: `have sound := fleet.sound` then `cases fleet` to activate all APIs. -/
structure Fleet (S : Shape R) : Prop where
  sound : (charged R).Sound
  goLandAPI : LandAPI S
  goChartedAPI : ChartedAPI R.k
  goOverAPI : OverAPI R
  goReelWarm : ReelWarm R
  goValid : R.Valid
  goTwinAPI : TwinAPI.{1} R
  goCrossWall : CrossWall R
  goScanAPI : ScanAPI R
  goPlateauAPI : PlateauAPI R
  goBlinkLaw : BlinkLaw R
  goCrownAPI : CrownAPI S
  goWallways : Wallways R
  goHomeAPI : HomeAPI R
  goDarkAPI : DarkAPI R
  goVNearAPI : VNearAPI R.k
  goOverHallAPI : OverHallAPI R
  goCarryAPI : CarryAPI R.toGround
  goReelLegible : ReelLegible R
  goMarkProper : MarkProper R.p R.k R.n R.E
  goPoint : AG.Good (pt R.k)
  goMarkActionLaws : MarkActionLaws R.p R.k R.n R.E
  goChowPointAPI : ChowPointAPI R.k
  goProperCancel : ProperCancel (Space R.k)
  goScreenAPI : ScreenAPI R
  goWheelways : Wheelways R
  goCrossTurn : CrossTurn R
  goMarketAPI : MarketAPI.{1} R

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT
