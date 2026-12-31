module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocSpine
public import OAI.NumberTheory.Langlands.FundamentalCurve.Input
public import OAI.NumberTheory.Langlands.Reel.Harvest
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCharacter
public import OAI.NumberTheory.Langlands.HeckeLFunctions.EnoughSpectra

import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.SkyTower
import OAI.NumberTheory.Langlands.EulerBridge

/-!
# Combining energies and arithmetic

Before closure; two cuts for the printing and movie factory.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open HeckeLFunctions

variable {B : Base} [B.Valid] (T : Tower B) [T.Valid]
    [_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocSpine] [HaveRestoration]

theorem rollInput_of [HaveCharacter] [HaveTails] [Wave.Integral T.K]
    [EnoughSpectra] [_root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveTheory.{0}] [PNT.DiscBound] :
    Roll.Input T.K :=
  T.roll_input EnoughSpectra.analytic fun _ => Param.fullEuler_eq_locFamily _

theorem stock_of [Roll.Input T.K] [PNT.EulerPNT] : Reel.Stock T.K :=
  Reel.stock T.sky

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
