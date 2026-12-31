module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Engine.Echo
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FrameOutlook
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.MeterLevel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.Scores
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowAPI

/-!
# Embedding height space into stable vectors at a level

`toSt` has target `L.St`, written expanded here. Its defining properties
`L.HasToSt` include efficient approximation by strict wire readings. See
`Wires.Engine.Echo`, `LevelSt`.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
@[expose] public section
open ArithmeticIntersections Shadow ED Forms
open scoped InnerProductSpace

variable [Division] {B : Base} [B.R.NeutralTensor] {T : Tower B}

variable [Algebra K0 B.k] [Points B.k] [Points.FramesAPI B.k]
variable [SecondCountableTopology T.K] (L : T.Level) [L.CoreScores]

def toSt : L.height →L[ℂ] (L.score.meter B.k).St B.model :=
  (L.engine.toSt B.heightScalar L.frame (L.score.meter B.k)).comp L.height.subtypeL

/-- A vector read at its entire orbit with strict coefficients. -/
abbrev Echo (v : L.height) {X : B.R.NG} {C : CommAlgCat.{0} B.k}
    (ρ : C →ₐ[B.k] L.wires.End X) (p : Phi C) :=
  L.engine.Echo B.heightScalar L.height (fun w z => (L.hPull z w).val) v ρ p

/-- Core properties of the embedding. -/
class HasToSt : Prop where
  engine_calibrated : L.engine.Calibrated B.heightScalar
  engine_toSt : L.engine.HasToSt B.heightScalar L.frame (L.score.meter B.k)
  echoes : L.engine.Echoes B.heightScalar L.height (fun w z => (L.hPull z w).val)

export HasToSt (engine_calibrated engine_toSt echoes)

variable [L.HasToSt]

theorem norm_toSt (v : L.height) : ‖L.toSt v‖ = ‖v‖ :=
  L.echoes.norm_eq L.engine_toSt v

theorem dense_echo : Dense {v | ∃ (X : B.R.NG) (C : CommAlgCat.{0} B.k)
    (ρ : C →ₐ[B.k] L.wires.End X) (p : Phi C), L.Echo v ρ p} :=
  L.echoes.dense

theorem sees_toSt {v : L.height} {X : B.R.NG} {C : CommAlgCat.{0} B.k}
    {ρ : C →ₐ[B.k] L.wires.End X} {p : Phi C}
    (h : L.engine.Sees B.heightScalar v ρ p) :
    L.toSt v = L.frame.vWire (L.score.meter B.k) X ρ p :=
  h.toSt L.engine_toSt

/-- As an isometry. -/
def toStIso : L.height →ₗᵢ[ℂ] (L.score.meter B.k).St B.model where
  toLinearMap := L.toSt.toLinearMap
  norm_map' := L.norm_toSt

theorem toSt_injective : Function.Injective L.toSt := L.toStIso.injective

theorem toSt_inner (v w : L.height) : ⟪L.toSt v, L.toSt w⟫_ℂ = ⟪v,w⟫_ℂ :=
  L.toStIso.inner_map_map _ _

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
