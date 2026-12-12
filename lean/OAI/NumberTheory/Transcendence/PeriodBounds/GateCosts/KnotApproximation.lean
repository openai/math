module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.QuantumKnots
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.TemperatureCondition
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.OriginalSpaces
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ThetaMatrix
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.LatticeHoles
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.MeasurableBoundary

/-!
# Approximation by quantum knots (*Arithmetic estimates* Lemma F.19, also *p-adic Schanuel*)

One whole-list failure event; frequencies arbitrary prime-to-three levels.
See also `LoopPrice` for explicit correction prices.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel ThetaGates Filter
open scoped UpperHalfPlane

section
variable [InterpolationSystem] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
  (n : ℕ) {l : Level} {τ : ℍ} {β : Plane ℝ} {k R : ℝ} {b : Frame}

/-- Boundary knot field. -/
def loops (D : ℝ) (v : Voyage τ β k R (l.starts b τ)) :=
  fun ζ : Circle => loopKnot F n Bool D (fun f => red l.N (v.knot ζ f))

end

/-- The quantum knot estimate. -/
class QuantumKnots : Prop where
  represents (l : Level) (τ : ℍ) (b : Frame) (w : l.Half)
      (h : IsUnit (l.gate b w τ)) :
    ∃ g : l.F → ComplexGL l.Wire, (∀ f, (g f).val = l.gate b w τ f) ∧
      (ComplexGL.block g).val = l.total b w τ
  well [InterpolationSystem] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
    (n : ℕ) {l : Level} {τ : ℍ} {β : Plane ℝ} {k R : ℝ} {b : Frame}
    (D : ℝ) (v : Voyage τ β k R (l.starts b τ)) :
    Simple (loops F n D v)
  approx (K : Set ℍ) (hK : IsCompact K) (B : Set (Plane ℝ)) (hB : IsCompact B)
    (hβ : ∀ β ∈ B, (2:ℝ) • β ∉ Set.range inc) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ᶠ k in atTop, ∀ l : Level, ∀ᶠ R in atTop, ∀ τ ∈ K, ∀ β ∈ B, ∀ (b : Frame) (w : l.Half)
    (v : Voyage τ β k R (l.starts b τ))
    [InterpolationSystem] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] [F.MatchedTemperature],
    F.k = k → ∀ (n : ℕ) (D : ℝ), 0 ≤ D →
    ∀ (g : l.F → ComplexGL l.Wire), (∀ f, (g f).val = l.gate b w τ f) →
      dist (ThetaGates.center (loops F n D v)) (travel g (reader F n l.F l.Wire (-D) 0 1))
        ≤ F.unit n * C

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
