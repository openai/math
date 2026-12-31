module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.AlignUnary
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FrameLevel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.LevelSt
public import OAI.NumberTheory.Langlands.FundamentalCurve.GameLevelAPI
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.FundamentalCurve.HeightAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.LevelFee
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveGeometry.Geometry
import OAI.NumberTheory.Langlands.FundamentalCurve.Spot
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveWindowDepth.Window
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCompact.Compact
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.GroundTop
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.AlignClosureFactory
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.MeterClosureRun
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Mirror
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.XBrass

/-!
# Closure of unary transfer relative to spines and metering
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open Pairing Forms ED Context
open scoped InnerProductSpace

attribute [local instance] InnerProductSpace.complexToReal

variable {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]
variable [SecondCountableTopology T.K] [Division] [Division.Laws] [PencilExtension.{0}]
variable [Framed.ProductLaw] [Algebra K0 B.k]
variable [Points B.k] [Points.FramesAPI B.k] [Points.HeightAPI B.k]
variable {L : T.Level} [L.Outlook] [L.CoreScores] [L.Stable] [L.HasToSt] [L.Playing]
variable {H : Harmonic L.ground.K} {m : Metering (L.groundKit H)} {i : H →ₗᵢ[ℂ] L.height}

public theorem unary_proved
    (he : ∀ a, B.R.kEnd (algebraMap K0 B.k a) = B.scalar a)
    (hl : (L.game.stage (free _ 1)).Localizes 1 L.score)
    (fr : (L.game.single L.score).Fracs)
    (hv : m.Valid) (hp : m.perp = L.transverseFee)
    (proj : ∀ (C : CommAlgCat.{0} B.k) (τ : C →ₐ[B.k] B.model.R) (p : Phi C)
      (v : H), ⟪v,m.vmap τ p⟫_ℝ = (⟪L.toSt (i v), L.opMeter.v B.model τ p⟫_ℂ).re) :
    L.Unary H m i := by
  let := HaveGeometry.proved
  let := HaveCompact.proved
  let := HaveSpot.proved
  let := HaveWindowDepth.proved
  let := L.running_proved
  let := L.mint_proved he
  refine unary_of_brass (Game.chime hl fr) ?_
    (facing_of_projection Stable.wireStable hv hp proj)
  intro n _ ι J D P _ _ _ _ z r
  exact factory_proved he hv hp z r

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
