module

public import OAI.NumberTheory.Langlands.MotionArtin
public import OAI.NumberTheory.Langlands.BaseArtin
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
import all OAI.NumberTheory.Langlands.FundamentalCurve.Valid

/-! Straight projections to Artin motions. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

variable {B : Base} (T : Tower B)

theorem galCompatible_iff :
    T.GalCompatible ↔ ∀ F : GField, T.Proj (B.artin F) (TimeGroup.map (GalCompact.artin T.K F)) :=
  Iff.rfl

theorem proj_artin [T.Valid] (F : GField) :
    T.Proj (B.artin F) (TimeGroup.map (GalCompact.artin T.K F)) :=
  T.galCompatible_iff.mp Valid.gal F

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
