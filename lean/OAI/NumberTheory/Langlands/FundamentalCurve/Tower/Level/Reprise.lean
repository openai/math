module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Finale
public import OAI.NumberTheory.Langlands.Base.Scalar
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Facing
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.FundamentalCurve.HeightAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FestProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.ShowProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Casting
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Mount
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Barrack
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FrameClosureLevel
import OAI.NumberTheory.Langlands.FundamentalCurve.FrameClosureBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FramePositive
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Transverse
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveWindowDepth.Window
import OAI.NumberTheory.Langlands.FundamentalCurve.Spot
import OAI.CategoryTheory.Langlands.DiffuseClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CofferProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TotalProof
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCompact.Compact

/-!
# Reprise: exercising a festival at the desk
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections

open HeckeLFunctions Align ED Pairing Forms
open scoped BenchKit

variable {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]
  [SecondCountableTopology T.K]

public theorem reprise [Division] [Division.Laws] [PencilExtension.{0}]
    [Framed.ProductLaw] [Algebra K0 B.k] [B.ScalarCompat]
    [Points B.k] [Points.FramesAPI B.k] [Points.HeightAPI B.k]
    [HaveHeightSpectrum]
    {L : T.Level} [L.BenchKit] [L.Outlook] [L.Running]
    {m : Metering (L.groundKit L.harmonic)}
    (h : Facing m L.seat) : Encores m := by
  let := HaveStrictFraming.proved
  let := L.stock_proved
  let := T.feeLaw_proved
  let := T.feeLift_proved
  let := HaveWindowDepth.proved
  let := HaveSpot.proved
  let := HaveCompact.proved
  let := Arith.TotalOnKit.proved B.R
  let : L.Coffers := coffers_of
  have hr := L.hScalar_eq (Base.ScalarCompat.compat (B := B))
  have v : L.hScalar.Valid := Outlook.valid
  let := barrack v (HaveStrictFraming.arith v hr)
  have b := L.transverse_tariff
  intro _ _ _ _ _ _ _ _ g
  exact casts v b (shows b hr (fest_show h b g))

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
