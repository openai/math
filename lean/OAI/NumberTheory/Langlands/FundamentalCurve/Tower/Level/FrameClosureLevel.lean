module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FrameLevel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Stock
public import OAI.NumberTheory.Langlands.ED.Framed.FlatProductLaw.Flat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.LevelSt
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
import OAI.NumberTheory.Langlands.FundamentalCurve.FrameClosureBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Into
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.MeterClosureRun
import OAI.NumberTheory.Langlands.FundamentalCurve.HavePricing.MeterClosureBasic
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCompression.Compression
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSupply.Pack
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveManyScalars.Field

/-!
# Level embedding closure

Relative to spines and Outlook, Stable.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections ED Forms

variable {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B}
variable [T.Valid] [SecondCountableTopology T.K] (L : T.Level)

public theorem stock_proved : L.Stock := by
  let := HaveCompression.proved
  let := HaveSupply.proved
  let := (HaveSupply.supply L).inter
  exact L.stock (HaveCompression.compress L) (HaveSupply.diffuse B)

variable [Division] [Division.Laws] [PencilExtension.{0}] [Framed.FlatProductLaw]
variable [Algebra K0 B.k] [Points B.k] [Points.HeightAPI B.k] [Points.FramesAPI B.k]

public theorem hasToSt_proved [L.CoreScores] [L.Outlook] [L.Stable]
    (he : ∀ a, B.R.kEnd (algebraMap K0 B.k a) = B.scalar a) : L.HasToSt := by
  let := HavePricing.proved
  let := HaveFrameCalibration.proved
  let := HaveStrictFraming.proved
  let := HaveVisible.proved
  let := HaveSupply.proved
  let := HaveSupply.pencils B
  let := HaveManyScalars.proved
  let := L.running_proved
  let := L.stock_proved
  exact L.intoStable he Stable.wireStable

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
