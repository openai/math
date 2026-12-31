module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Spine
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.Correspondence
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.Forward
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.Ramanujan
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.SpineMatch
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.GlobalLanglandsGroupTransferProof
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Bridge
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.MackeyProof
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.SmoothProof
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.AbProof

/-! Assembly of the P6 spine. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open Closure

attribute [local instance]
  _root_.OAI.NumberTheory.Langlands.FundamentalCurve.enoughParam weak twist pu corr genuine recMatch

private theorem spineLocal : LocSpine where
  base := {
    base := _root_.OAI.NumberTheory.Langlands.FundamentalCurve.enoughParam
    genuine _ := inferInstance
  }
  compatible T := locCompatible T.K
  placed T := locPlaced T.K
  sm1 T := locSM1 T.K
  smooth T _ := by
    have := locPlaced T.K
    exact locSmoothSM1 T.K
  mackey T := locMackey T.K
  picard T := locPicard T.K
  transfer := by
    intro _ _ T _ _ _ T' _
    exact transferOfMatch T.K T'.K

theorem spine : Spine := by
  exact {
    base := spineLocal
    genuine T := genuine T
    weak T := weak T
    twist T := twist T
    pu T := pu T
    corr T := corr T
    real T := realCuspCorr T.K
    recMatch T := recMatch T
    param T := paramCorr T.K
    ab T := picardAb T.K
    llc := finiteLLC
    st := Closure.st
  }

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
