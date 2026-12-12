module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.GateSyntax


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation CAT ComplexGL
open Filter Topology
open scoped BigOperators
open Metric MeasureTheory

variable {ι : Type} {b : ChargeScale ι} {X : Safe b.arch}

open scoped Matrix.Norms.L2Operator in
class Measured (S : Safe b.arch → Type*) [Wires S]
    [∀ X, MetricSpace (S X)] [∀ X, WSpace (S X)] : Prop where
  major {A : Safe b.arch} (f : ∀ i, ℂ → Matrix (A i) (A i) ℂ)
    (hf : ∀ᶠ i in b.U, ContinuousOn (f i) (closedBall 0 1) ∧
      AnalyticOnNhd ℂ (f i) (ball 0 1))
    (g : (ι → ℂ) → (A ⇝ A))
    (hg : ∀ z, z = 0 ∨ (∀ i, ‖z i‖ = 1) → ∀ᶠ i in b.U, (g z).mat i = f i (z i))
    (x y : C(Circle, S A)) (c : C(Circle, ℝ))
    (h : ∀ (z : ι → Circle) (p : Circle), Tendsto z b.U (𝓝 p) →
      dist (run (g (fun i => (z i : ℂ))) (x p)) (y p) ≤ c p) :
    dist (run (g 0) (wCenter x)) (wCenter y) ≤ ∫ z, c z ∂OAI.Analysis.Harmonic.circleMeasure

variable {S : Safe b.arch → Type*} [Wires S] [∀ X, MetricSpace (S X)]

/-- Displacement by a floating gate. -/
def fare (x : S X) (g : Tube X) : ℝ := dist (run (glide g) x) x

abbrev LogField (X : Safe b.arch) := ∀ i, X i → ℝ

/-- power with possibly varying exponent. -/
def power (a : LogField X) (z : ι → ℂ) : Tube X :=
  bend fun i j => z i * a i j

def BoundedFourthMoment (a : LogField X) : Prop :=
  ∃ C, ∀ᶠ i in b.U, (𝔼 j, (b.t i * center (a i) j)^4) ≤ C

/-- Existence of origin with drift properties for diagonal gates.
In application taken from the actual origin in Hall. -/
class Calibrated (S : Safe b.arch → Type*) [Wires S] [∀ X, MetricSpace (S X)] : Prop where
  point (X : Safe b.arch) : ∃ o : S X, ∀ p : ∀ i, X i → ℂ, Light (bend p) →
    fare o (bend p) ≤ peak (bend p) ∧
    (BoundedFourthMoment (fun i j => (p i j).re) → fare o (bend p) = peak (bend p))

def Shields (x : S X) (a : LogField X) : Prop :=
  ∀ z : ι → ℂ, (∀ i, (z i).re = 0) → run (glide (power a z)) x = x

variable {P : Type*} [TopologicalSpace P]

def probe (g : P → Tube X) (p : ι → P) : Tube X := fun i => g (p i) i

/-- Strong continuity condition on a set of states, at a point of
the parameter set. Includes that the gates act. -/
def Strong (g : P → Tube X) (K : Set P) (z : P) (A : Set (S X)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ U ∈ 𝓝[K] z,
    ∀ v : ι → P, (∀ i, v i ∈ U) → BoundedSurj (probe g v) ∧
      ∀ x ∈ A, dist (run (glide (probe g v)) x) (run (glide (g z)) x) ≤ ε

variable {Y : Type*} [MetricSpace Y] [Space Y] [WSpace Y]

structure Keeps (A : Set Y) : Prop where
  closed : IsClosed A
  convex : ∀ x ∈ A, ∀ y ∈ A, ∀ t, chord x y t ∈ A
  stable : WClosed A

def hull (A : Set Y) : Set Y :=
  ⋂ (B : Set Y) (_ : Keeps B) (_ : A ⊆ B), B

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
