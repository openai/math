module

public import OAI.NumberTheory.Langlands.Base.Scalar
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.ED.Division.UnaryLaw
public import OAI.NumberTheory.Langlands.ED.Framed.FlatProductLaw.Flat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.AccessAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.FrameSurj
public import OAI.NumberTheory.Langlands.FramePull
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.FormsStableHeight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI.Optimizers
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TestClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedUniqueAPI.UniqueClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.ActionAPI
import OAI.NumberTheory.Langlands.ED.Mix.HeightClosureKernelAPI
import OAI.NumberTheory.Langlands.ED.Mix.HeightClosureMixLands
import OAI.NumberTheory.Langlands.FundamentalCurve.JetLevelAPI.Setup
import OAI.NumberTheory.Langlands.FundamentalCurve.HorizontalAPI.HorizontalClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI.TowerAPIClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HavePricing.MeterClosureBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Atlas
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSampleAPI.Sample
import OAI.NumberTheory.Langlands.FundamentalCurve.BesselAPI.BesselAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.FocusAPI.ClosureFocusAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.RunnerAPI.ClosureRunnerAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.SetupPricesAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.VerticalAPI.VerticalAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveShadow.Shadow
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveWireTransition.Transition
import OAI.NumberTheory.Langlands.FundamentalCurve.SlotJetAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RelClosure
import OAI.CategoryTheory.Langlands.DiffuseClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.HeightClosureTowerSetup
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.MeterClosureRun
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ThinKernel
import OAI.NumberTheory.Langlands.FundamentalCurve.StableFull

/-!
# Stable-height equivalence from the level embeddings
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections

open Level Forms ED

variable {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]
  [SecondCountableTopology T.K]
variable [Division] [Division.Laws] [PencilExtension.{0}] [Division.UnaryLaw]
  [Framed.FlatProductLaw] [Algebra K0 B.k] [B.ScalarCompat] [Points B.k]
  [Points.FramesAPI B.k] [Points.HeightAPI B.k] [Points.AccessAPI B.k]
  [Points.FramePull B.k] [Points.FrameSurj B.k]

public theorem stableHeight_of_embeddings
    [∀ L : T.Level, L.CoreScores] [∀ L : T.Level, L.HasToSt] :
    ∀ L : T.Level, L.StableHeight := by
  have := OptimizationAPI.proved
  have := SetupPricesAPI.proof
  have := HaveAtlas.proved
  have := LevelSampleAPI.proved
  have := JetLevelAPI.proved
  have := SlotJetAPI.proved
  have := Mix.kernelAPI
  have ctrl := T.kernelControl
  have := heightAPI
  have := Arith.DeviationAPI.proof
  have := Arith.RelAPI.proof
  have := Mix.landsAPI
  have := VerticalAPI.proof
  have := RunnerAPI.proof
  have := BesselAPI.proof
  have := FocusAPI.proof
  have := HaveShadow.proved
  have := HaveWireTransition.proved
  have := HavePricing.proved
  have := HorizontalAPI.proved
  have := TowerAPI.proved
  have := Arith.BasedLifts.proved
  have := Arith.BasedUniqueAPI.proved
  have := Arith.BasedTestAPI.proved
  have : ∀ L : T.Level, L.Running := fun L => L.running_proved
  exact stableHeight T.heightSetup_proved (fun a => (Base.ScalarCompat.compat a).symm) ctrl

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
