module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.TorusPaths.FrameCompatibility
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Encoding.TwoStageEncoding
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.PathTransport

/-!
# Transport along a coded torus path

A choice of code for each leg determines the corresponding path comparison.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel
open OAI.NumberTheory.Transcendence.Schanuel ThermalPrice TorusPaths Calibration

section
variable {I : Type} {p n L : ℕ} [Fact p.Prime]
variable {C : GrowthScale I} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet C z t tc L} {B : Base P}

def TwoStageEncoding.leg {r : PolylogEncodingShape P.h P.sel} (g : TwoStageEncoding B r) (i : I) (e : PathStep (ThetaLimit n)) :
    r.shape.Code :=
  e.selectExceptional (g.code i false) (g.code i true)

end

def Calibration.HasPathTransport : Prop :=
  ∀ [HasFullValueGroup] [StateSpace.Facts] {p n L : ℕ} [Fact p.Prime] [Fact L.Prime], L ≠ p →
  ∀ {D : IntegralScale} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
    {P : Packet D.clock z t tc L} {B : Base P} {r : PolylogEncodingShape P.h P.sel}
    (g : TwoStageEncoding B r)
    {d : ℕ} {s : MeasurementStage (P.job d)} {u : LocalPriceExtension p} (l : SimultaneousMarking g.preset s u)
    {v : PermutationRepresentation s L r.shape} {w : WidthProfile} (y : TransportFamily v w),
    w.ScaleBounded (P.job d) → y.MatchesFrames ThetaLimit.v ThetaLimit.w g.leg l.logs →
      ∀ α, Nonempty (PathTransport l r y α)

end OAI.NumberTheory.Transcendence.PadicSchanuel
