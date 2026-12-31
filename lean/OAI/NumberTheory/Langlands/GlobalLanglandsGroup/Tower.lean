module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.Canonical
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.LevelTower

/-! The canonical coefficient assignment for P2 towers. -/

@[expose] public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

instance {B} (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [Stabilizers T.K] : HasCoeff T.K :=
  Forward.canonical T.K

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
