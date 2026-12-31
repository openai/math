module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Launch
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Mint
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
public import OAI.NumberTheory.Langlands.FundamentalCurve.HeightAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.AlignFactory
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Mount
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FramePositive
import OAI.NumberTheory.Langlands.FundamentalCurve.FrameClosureBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FrameClosureLevel
import OAI.NumberTheory.Langlands.FundamentalCurve.HavePricing.MeterClosureBasic
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Transverse
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveManyScalars.Field
import OAI.CategoryTheory.Langlands.DiffuseClosure
import OAI.NumberTheory.Langlands.WireSys.ArithModel.Resolution.Realizes
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ResolutionAPI.DryClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI.TowerAPIClosure

/-!
# Production closure

Relative to ED and points spine.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections

open Pairing HeckeLFunctions ED Forms

variable {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]
variable [SecondCountableTopology T.K]
variable [Division] [Division.Laws] [PencilExtension.{0}] [Algebra K0 B.k]

public theorem mint_proved (L : T.Level) [L.Outlook]
    (he : ∀ a, B.R.kEnd (algebraMap K0 B.k a) = B.scalar a) :
    L.Mint := by
  let := L.stock_proved
  let := HaveStrictFraming.proved
  have v : L.hScalar.Valid := Outlook.valid
  refine L.mint v (HaveStrictFraming.arith v (L.hScalar_eq he)) ?_
  intro d _ A ha Z hz
  funext x w
  simp only [rowDefect, Outlook.gram_spect ha hz,
    L.spect_real (Outlook.ambient_valid (L := L)) ha hz]

variable [Framed.ProductLaw] [Points B.k] [Points.FramesAPI B.k] [Points.HeightAPI B.k]
variable {L : T.Level} [L.CoreScores] [L.Running] [L.Outlook] {H : Harmonic L.ground.K}

public theorem factory_proved {m : Metering (L.groundKit H)}
    (he : ∀ a, B.R.kEnd (algebraMap K0 B.k a) = B.scalar a)
    (hv : m.Valid) (hp : m.perp = L.transverseFee) : Factory m := by
  let := L.stock_proved
  let := T.feeLaw_proved
  let := HaveManyScalars.proved
  let := HavePricing.proved
  let := TowerAPI.proved
  let := Arith.ResolutionAPI.proved_false
  let := L.complete
  let : L.D.sub.arithModel.R.Coherent := inferInstanceAs B.R.Coherent
  let : L.H.Coherent := (L.D.sub.horiz_valid false (by simp)).realizes.coherent
  intro n _ ι J D P _ _ _ _ z r
  exact factory Outlook.valid (L.hScalar_eq he) hv hp z r

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
