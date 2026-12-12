module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison.GeometricApproximation
public import OAI.NumberTheory.Transcendence.PadicSchanuel.TorusPaths.FrameCompatibility

/-!
# Flag transport and Fourier frame agreement

A flag program admits transports with horizontal estimates and with the specified local Fourier
frames on its torus paths.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel

open OAI.NumberTheory.Transcendence.Schanuel Filter ModelComparison TorusPaths Calibration
open scoped Topology

def FlagConstruction : Prop :=
  ∀ [StateSpace.Facts] [Recenter.Laws] {p n L : ℕ} [Fact p.Prime] [Fact L.Prime]
    {D : IntegralScale} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
    {P : Packet D.clock z t tc L} {B : Calibration.Base P} {d : PolylogEncodingShape P.h P.sel}
    (g : TwoStageEncoding B d),
  ∃ E, ∀ s : MeasurementStage (P.job d.d), E + 10*d.R ≤ s.N →
   ∀ F : Sprite g.preset s, (∀ arc, (g.profile E F arc).ScaledTame s.K.tall s.S s.N) ∧
    ∀ logs : Bool → s.f.I → ℕ → ThetaLimit n → ℂ,
      (∀ᶠ i in s.f.V, ∀ arc, Tendsto (logs arc i) OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud
        (𝓝 ((F.torusCenters i).ℓ arc false false))) →
     ∀ (b : MeasurementData s) (U ε : ℝ), 1 ≤ U → 0 < ε →
      ∃ w y, MonodromyApproximation b g E F (w := w) y U ε ∧
        y.MatchesFrames ThetaLimit.v ThetaLimit.w (fun m e => e.selectExceptional (g.code m false) (g.code m true)) logs

end OAI.NumberTheory.Transcendence.PadicSchanuel
