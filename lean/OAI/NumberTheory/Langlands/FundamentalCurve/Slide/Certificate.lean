module

public import OAI.Probability.Langlands.ProbabilityDefs
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Sliding variation inequality: certificate

Paper 2 variation argument. A certificate for a pressure consists of
price-sweep estimates on approximating pressures (scenarios). Sweep from
prices so high nothing is demanded to prices so low everything is bought.
On each step evaluate the increment starting at a point and at a slightly
shifted point, charging a quadratic rent for the velocity. The sum of these
difference quotients is controlled by a known quadratic plus the capacities
(call values) of a fixed collection of slope laws.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Slide

open MeasureTheory Filter Topology

abbrev Price (n : ℕ) := Fin n → ℝ

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def shift (p : Price n) (r : ℝ) : Price n := fun i => p i + r

def Box (R : ℝ) (p : Price n) : Prop :=
  Monotone p ∧ ‖p‖ ≤ R

/-- A finite system of price steps with telescoping from s to t. -/
structure Path {ι : Type} [Fintype ι] (R : ℝ)
    (s t : Price n) (p q : ι → Price n) (j : ι → Fin n) (l : ι → ℝ) : Prop where
  start : Box R s
  finish : Box R t
  before (a) : Box R (p a)
  after (a) : Box R (q a)
  pos (a) : 0 < l a
  step (a i) : p a i = q a i + if i = j a then l a else 0
  telescope (f : Price n → ℝ) : (∑ a, (f (q a) - f (p a))) = f t - f s

/-- Approximate price-sweep estimate on a box. Eventually as h ↓ 0, the
approximant U h is uniformly Lipschitz and close to W. The difference
estimate itself need only be eventual for each fixed configuration. -/
structure Scenario (W : E → Price n → ℝ) (D e : E → ℝ)
    (y : Fin n → ℝ) (c : Fin n → ℝ → ℝ)
    (B R ε : ℝ) (U : ℝ → E → Price n → ℝ)
    (penalty : E → Price n → Price n → Fin n → ℝ → ℝ := 0) : Prop where
  lip : ∃ K : ℝ, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ x x' p p', ‖x‖ ≤ R → ‖x'‖ ≤ R → Box R p → Box R p' →
    |U h x p - U h x' p'| ≤ K * (‖x - x'‖ + ‖p - p'‖)
  approx : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ x p, ‖x‖ ≤ R → Box R p → |U h x p - W x p| ≤ ε
  inequality {ι : Type} [Fintype ι]
    {s t} {p q : ι → Price n} {j l}
    (path : Path (R-1) s t p q j l)
    (x : E) (v : ι → E) (r : ι → ℝ)
    (hx : ‖x‖ ≤ R-1) (hi : ∀ i, B * ‖x‖^2 + 1 ≤ s i) (lo : ∀ i, t i ≤ -(B * ‖x‖^2 + 1))
    (hv : ∀ a, ‖v a‖ ≤ R) (hr : ∀ a, |r a| ≤ R)
    (hf : (Fintype.card ι : ℝ) ≤ R) (hlen : ∀ a, 1 / R ≤ l a) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      e x - (∑ i, t i * y i) +
        (∑ a, ((U h (x + h • v a) (shift (q a) (h * D (v a))) -
           U h (x + h • v a) (shift (p a) (h * D (v a)))) -
          (U h x (q a) - U h x (p a))) / h)
      ≤ ε + ∑ a, (r a * (W x (q a) - W x (p a)) + l a * c (j a) (r a) -
        penalty x (p a) (q a) (j a) (l a))

/-- Certificate of the pressure W with rent form D, mixed term e, totals y
and calls c, bound B on the objective. -/
def Certificate (W : E → Price n → ℝ) (D e : E → ℝ)
    (y : Fin n → ℝ) (c : Fin n → ℝ → ℝ) (B : ℝ)
    (penalty : E → Price n → Price n → Fin n → ℝ → ℝ := 0) : Prop :=
  ∀ R : ℝ, 1 < R → ∀ ε : ℝ, 0 < ε → ∃ U, Scenario W D e y c B R ε U penalty
