module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Interpolation.EnergyRecovery
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.MovingFrames

/-!
# Split and budget readings for the auxiliary Hermitian form
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.TransverseCharts

open Filter Set Metric
open scoped Topology Matrix.Norms.Frobenius
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

variable {Ω I : Type}

open MeasureTheory LimitStates
open scoped Alphabet

@[expose] public section

def gang {I : Type} (p : I → ℤ) [Digit] {B : Batch Ω} {t : Therm}
    (W : Square B t) (ω : Ω) (i : I) :=
  W.raw (p i, -p i) ω

section

variable [Fintype I] [DecidableEq I]
variable [Digit] [Arena.Facts] {B : Batch Ω} {t : Therm}

variable [B.VanishingBatch] [∀ i, (B.arena i).Spry]

def HermitianCost (S : Station B t) (P : PairGauge) (p : I → ℤ)
    (g : Ω → SchwarzBounds.Gauge I) : Prop :=
  ∀ᶠ ω in B.U,
    let f := gang p S.W ω
    (∀ i j, Vec.Edge (f i) (f j)) ∧
    (∀ z ∈ closedBall 0 1, ∀ v, Vec.Quiet f (SchwarzBounds.head p (g ω) z v)) ∧
    ∀ T, Vec.Appraisal T →
      ∃ d, Vec.Formula Vec.general Vec.glCoord (StateSpace.cfamily f) T d ∧
        Vec.Partials P f d ∧
        ∀ᵐ z ∂volume.restrict (ball 0 1),
          T.cost (picture S p g ω) z =
            d.bill (SchwarzBounds.flat (g ω) z 1) (SchwarzBounds.flat (g ω) z Complex.I)

end

class Invoice : Prop extends Arena.Facts where
  connection {I : Type} [Fintype I] [DecidableEq I]
      {F} {p : I → ℤ} {Q g C} (h : Steady F p Q g C) {z}
      (hz : z ∈ closedBall 0 1) :
    SchwarzBounds.Split p g z ∧ ∀ i j, ‖SchwarzBounds.flat g z 1 i j‖ ≤ C^2
  estimate [Digit] {Ω} {B : Batch Ω} [B.VanishingBatch] [∀ i, (B.arena i).Spry]
      {t} {S : Station B t} {P σ} (h : S.Ready P σ) (m : Vec.Matches P)
      {I : Type} [Fintype I] [DecidableEq I]
      {p : I → ℤ} {g F} (range : InScale S.N p) (c : Camera B.U F p g) :
    HermitianCost S P p g ∧ Budget S P p g

end

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.TransverseCharts
