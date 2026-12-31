module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.ProfileDegree
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Ground
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.DivPull
import Mathlib.MeasureTheory.Group.Integral

/-! Turns and degree. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open TimeGroup _root_.MeasureTheory
open scoped CompactlySupported

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  [SecondCountableTopology T.K]
  (L : T.Level) [L.CompactLaws]

local instance : ContinuousConstSMul L.ground.Z L.ground.Pt :=
  inferInstanceAs (ContinuousConstSMul L.Z L.CompactPt)

lemma divDeg_turn (z : L.Z) (f : C_c(L.CompactPt, ℝ)) :
    L.divDeg (L.ground.turn z f) = scale z * L.divDeg f := by
  rw [divDeg_def,divDeg_def, ← tsum_mul_left]
  refine tsum_congr fun v => ?_
  change (∫ x, scale z * f (z • x) ∂(L.compactLaw v)) = _
  rw [integral_const_mul, integral_smul_eq_self]

lemma turn_unit (z : L.Z) (v) :
    L.ground.turn z (L.cycleUnit v) = scale z • L.cycleUnit v := by
  classical
  ext x
  change L.CompactPt at x
  change scale z * L.cycleUnit v (z • x) = scale z * L.cycleUnit v x
  rw [cycleUnit_apply, cycleUnit_apply, CompactPt.label_smul]

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
