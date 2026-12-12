module

public import OAI.NumberTheory.Transcendence.MixedTate.Cell.SFT
public import OAI.NumberTheory.Transcendence.Curves.PeriodDefs
public import OAI.NumberTheory.Transcendence.Curves.Cobar.API
public import OAI.NumberTheory.Transcendence.MixedTate.Nori.Curve
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Period

/-! # Frame periods of curve path cells -/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Curves.Cobar

class CurveFrameField : Prop where
  one {U : SchFT qbar} [IsAffine U.X] (h : MixedTate.IsCurve U)
      {I : Type} [DecidableEq I] [Fintype I]
      (r : (Cell.single U).Frames (algebraMap qbar ℂ) 1 I) (i j : I) :
    r.period i j ∈ periodField
  path {U : SchFT qbar} [IsAffine U.X] (h : MixedTate.IsCurve U)
      {x y : 𝟙_ _ ⟶ U} {n : ℕ}
      {I : Type} [DecidableEq I] [Fintype I]
      (r : (path x y n).Frames (algebraMap qbar ℂ) 0 I) (i j : I) :
    r.period i j ∈ periodField

end OAI.NumberTheory.Transcendence.Curves.Cobar
