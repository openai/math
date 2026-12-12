module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.DimerDistanceModels
public import OAI.Analysis.MatrixBoosts
public import OAI.NumberTheory.Transcendence.Schanuel.Return.Orbits

/-!
# Risk-controlled walks of elliptic frames

A walk increments a frame by a circular boost. A nonnegative risk function
decreases under circle averaging and controls the states where the walk
can continue. The family bounds distinguish modular deck transformations
from the residualFrames frames, with stronger bounds at low-risk terminal states.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open OAI.Analysis OAI.Analysis.Harmonic Schanuel Schanuel.EllipticReturn
  Schanuel.MovingFlags Schanuel.Return
open Filter
open scoped MatrixGroups UpperHalfPlane Topology OAI.Analysis.Harmonic

structure EllipticBoostWalk where
  region : SL(2, ℝ) → Prop
  risk : SL(2, ℝ) → ℕ → ℝ
  step : SL(2, ℝ) → Circle → SL(2, ℝ)
  deck : SL(2, ℝ) → Deck

abbrev realDeck (d : Deck) : SL(2, ℝ) := ((d : SL(2, ℤ)) : SL(2, ℝ))

def EllipticBoostWalk.residualFrame (w : EllipticBoostWalk) (γ : SL(2, ℝ)) : SL(2, ℝ) :=
  (realDeck (w.deck γ))⁻¹ * γ

theorem EllipticBoostWalk.deck_mul_residualFrame (w : EllipticBoostWalk) (γ : SL(2, ℝ)) :
    realDeck (w.deck γ) * w.residualFrame γ = γ :=
  mul_inv_cancel_left ..

theorem EllipticBoostWalk.deck_smul_orbitPoint (w : EllipticBoostWalk) (γ : SL(2, ℝ)) :
    w.deck γ • dimerOrbitPoint (w.residualFrame γ) = dimerOrbitPoint γ := by
  change realDeck (w.deck γ) • w.residualFrame γ • UpperHalfPlane.I = _
  rw [← mul_smul, deck_mul_residualFrame]

structure IsControlledByRisk (w : EllipticBoostWalk) (δ : ℝ) : Prop where
  root : w.region 1
  nonneg (γ n) : 0 ≤ w.risk γ n
  child {γ} (m) : w.risk γ (m + 1) < 1 → ∀ ζ, w.region (w.step γ ζ)
  cont (γ m) : Continuous (fun ζ => w.risk (w.step γ ζ) m)
  drift (γ m) : (∫ ζ, w.risk (w.step γ ζ) m ∂circleMeasure) ≤ w.risk γ (m + 1)
  step_matrix (γ ζ) : dimerFrameRepresentation (w.step γ ζ) = dimerFrameRepresentation γ * (boost δ ζ).val
  disk (γ) : ∃ t : ℂ → ℍ,
    AnalyticOnNhd ℂ (fun z => (t z : ℂ)) (Metric.closedBall 0 1) ∧
    t 0 = dimerOrbitPoint γ ∧ ∀ ζ : Circle, t ζ = dimerOrbitPoint (w.step γ ζ)

variable {ι : Type}

abbrev ellipticFrameGerm (M : DigitScale ι) (h : ι → SL(2, ℝ)) :=
  matrixGerm M.U (fun i => dimerFrameRepresentation (h i))

abbrev residualFrames (w : ι → EllipticBoostWalk) (γ : ι → SL(2, ℝ)) : ι → SL(2, ℝ) :=
  fun i => (w i).residualFrame (γ i)

structure DeckTransformationBounds (M : DigitScale ι) (d : ι → Deck) : Prop where
  gaussianBounds : BoundedGaussianGL M (fun i => cayley (d i))
  matrixBounds : M.WideGL (ellipticFrameGerm M (realDeck ∘ d)) (ellipticFrameGerm M (realDeck ∘ d)⁻¹)
  dimerMatrixBounds : M.WideGL (dimerFrameGerm M (realDeck ∘ d)) (dimerFrameGerm M (realDeck ∘ d)⁻¹)

structure ResidualModerateBounds (M : DigitScale ι) (h : ι → SL(2, ℝ)) : Prop where
  tile : ∃ a : SL(2, ℤ), ∀ᶠ i in M.U, InTile (M.N i) (a • dimerOrbitPoint (h i))
  matrixBounds : M.K.log.TwoWay .mild (ellipticFrameGerm M h) (ellipticFrameGerm M h⁻¹)
  dimerMatrixBounds : M.K.log.TwoWay .mild (dimerFrameGerm M h) (dimerFrameGerm M h⁻¹)

structure ResidualSubpowerBounds (M : DigitScale ι) (h : ι → SL(2, ℝ)) : Prop where
  tile : ∃ a : SL(2, ℤ),
    (∀ᶠ i in M.U, InTile (M.N i) (a • dimerOrbitPoint (h i))) ∧
    (∀ᶠ i in M.U, (a • dimerOrbitPoint (h i)).im ≤ √√(M.r i))
  matrixBounds : M.SmallGL (ellipticFrameGerm M h) (ellipticFrameGerm M h⁻¹)
  dimerMatrixBounds : M.SmallGL (dimerFrameGerm M h) (dimerFrameGerm M h⁻¹)

structure ControlledBoostWalkFamily (M : DigitScale ι) (T δ : ι → ℝ) where
  walk : ι → EllipticBoostWalk
  laws : ∀ᶠ i in M.U, IsControlledByRisk (walk i) (δ i)
  risk_tendsto_zero (n : ι → ℕ) : (∀ᶠ i in M.U, n i * δ i ^ 2 ≤ T i) →
    Tendsto (fun i => (walk i).risk 1 (n i)) M.U (𝓝 0)
  deck_bounds (γ : ι → SL(2, ℝ)) : (∀ᶠ i in M.U, (walk i).region (γ i)) →
    DeckTransformationBounds M (fun i => (walk i).deck (γ i))
  residual_bounds (γ : ι → SL(2, ℝ)) : (∀ᶠ i in M.U, (walk i).region (γ i)) →
    ResidualModerateBounds M (residualFrames walk γ)
  terminal_bounds (γ : ι → SL(2, ℝ)) : (∀ᶠ i in M.U, (walk i).risk (γ i) 0 < 1) →
    ResidualSubpowerBounds M (residualFrames walk γ)

/-- Existence of controlled walks with sufficiently small positive steps. -/
def HasControlledBoostWalks : Prop :=
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ {ι : Type} (M : DigitScale ι) (T δ : ι → ℝ),
    Tendsto (fun i => (M.N i : ℝ) / (M.k i * √(M.r i))) M.U (𝓝 0) →
    (∀ i, 1 ≤ T i) →
    Tendsto (fun i => T i / M.N i) M.U (𝓝 0) →
    (∀ᶠ i in M.U, 0 < δ i ∧ δ i < δ₀) →
    Nonempty (ControlledBoostWalkFamily M T δ)

end OAI.NumberTheory.Transcendence.IteratedPeriods
