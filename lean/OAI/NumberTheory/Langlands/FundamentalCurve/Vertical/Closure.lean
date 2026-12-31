module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.SurfaceH
public import OAI.NumberTheory.Langlands.Serre.AbelClosure
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.LossStudio
import OAI.NumberTheory.Langlands.FundamentalCurve.DiagonalClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.StudioProof
import OAI.CategoryTheory.Langlands.DensityClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PenaltyAPI.PenaltyClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.OpticAPI.OpticClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Active
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel

import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Builder
import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.SpectrumBuilder
import OAI.NumberTheory.Langlands.FundamentalCurve.GammaAPI.GammaClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Atlas
import OAI.NumberTheory.Langlands.FundamentalCurve.OptimizerClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tests
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LineClosure
import OAI.NumberTheory.Langlands.TensorFactorAPI.FactorClosure

/-!
# Vertical categories and cohomology — targets
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Cohom

attribute [local instance]
  HaveTiltTrick.proved
  ActiveTapeAPI.proved
  KernelAPI.proved
  OpticAPI.proved
  PenaltyAPI.proved
  DiagonalAPI.proved

variable {B : Base} [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid]
  [SecondCountableTopology T.K]

/-- The vertical category theorem. -/
theorem surface : SurfaceTheorem T := by
  have := FocusSlopeAPI.proved
  have := DeviationAPI.proof
  have := GammaAPI.proved
  have := CriterionAPI.proved
  have := HingeAPI.proved
  have := HaveAtlas.proved
  have := spectrum_of T
  have := LineResolutionAPI.proved
  have := LineLiftAPI.proved
  have := TensorFactorAPI.proved.{0}
  exact family_exists T

theorem simultaneous : Simultaneous T := by
  obtain ⟨studio⟩ := Film.studio
  exact simultaneous_of (surface T)

/-- The cohomology and pencil theorems (saturated graded formulation). -/
theorem surfaceH : SurfaceHTheorem T := by
  intro A _ _ D h J _ y L
  obtain ⟨_, c, _⟩ := simultaneous T A D h
  exact ⟨_, c y L⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
