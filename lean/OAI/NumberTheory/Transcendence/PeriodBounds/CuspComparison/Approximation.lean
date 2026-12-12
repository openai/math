module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ActivationIdentity


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Noon

open OAI.NumberTheory.Transcendence.Schanuel Circuit CAT ThetaGates SurfaceMetric Lamp Filter
open scoped UpperHalfPlane MatrixGroups Alphabet

/-- Price with F5 constants. -/
def score (C : ℝ) (d : ℝ → ℝ) (height k : ℝ) :=
  C / k + d height / k ^ 2

/-- Growing and slow enough (asymptotic upper bound; we use this for d ≥ 0). -/
def Metered (d H : ℝ → ℝ) : Prop :=
  Tendsto H atTop atTop ∧
  ∃ M : ℝ, ∀ᶠ k in atTop, d (H k) / k ^ 2 ≤ M / k

/-- Choice of F5 constants that admits actual deployments. -/
structure Scores (C : ℝ) (d : ℝ → ℝ) : Prop where
  pos : 0 ≤ C
  nonneg (t) : 0 ≤ d t
  pay (t : ℝ) (ht : 1 ≤ t)
    [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
    [F.Admit Bool] [F.MatchedTemperature] (l : Level) [Alphabet l.S] [Alphabet l.A] [Alphabet l.F]
    (n : ℕ) (pw : Powered l) :
    Delivered F l n t (score C d t F.k)

/-- Price with overhead has an O(1/k) upper bound. -/
def CuspScoreBound (C : ℝ) (d H : ℝ → ℝ) :=
  ∃ M : ℝ, 0 < M ∧ ∀ᶠ k in atTop, score C d (H k) k + 1/k ≤ M/k

section
variable [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]

/-- Putting xi of the symmetric band on stage (spectators appended). -/
def stage [F.Admit Bool] (l : Level) [Alphabet l.S] [Alphabet l.A] {n}
    (e : PeriodBounds.box Duo n ≃ l.S) (xi : F.A (PeriodBounds.box Duo n)) : Lamp.box F l :=
  shelve F l (run e xi)

/-- Uniform estimate for landed fields.
Height t; simultaneous across levels matching n,
and all the landing parameters. -/
def ActivationApproximant (a : ComplexState F.A .unit Unit) (t : ℝ) (n : ℕ)
    (L : ℝ) (K : Set ℍ) (ε : ℝ) : Prop :=
  ∀ [F.Admit Bool] (P : ℕ), RadixGauge L F.k P →
  ∀ l : Level, Range P l n n →
  ∀ [Alphabet l.S] [Alphabet l.A] [Alphabet l.F] (e : PeriodBounds.box Duo n ≃ l.S),
    DigitCoordinates P l (.radius n) e →
    ∀ (j : ℕ) (R : LevelThreeModel) (hc : Coast R.g R.p) (r : Roof R.p)
      (b J) (s : Start F l j r b t J) (p : Landing hc s), DescendedField p →
      ∀ τ ∈ K, dist (psi p τ) (stage F l e (plume a τ n)) ^ 2 ≤ ε * Real.log F.k

end

class HodgeEstimate : Prop where
  songs : ∃ C d, Scores C d
  slow (d : ℝ → ℝ) : ∃ H, Metered d H ∧ (∀ k, 1 ≤ H k)
  budget (C : ℝ) (d H : ℝ → ℝ) (hs : Metered d H) : CuspScoreBound C d H
  performs [OriginalSpaceLaws] [Digit] {α : Type} (S : ThetaSystems α) (f : Filter α)
    (m : ∀ i, Meter (S.A i)) (v)
    (h : AsymptoticMeasurements f S.k m) (s : ControlledSeed f S.k m .unit plusQ v)
    (t : α → ℝ) (ht : Tendsto t f atTop)
    (L : ℝ) (hL : 1 ≤ L) (K : Set ℍ) (hK : IsCompact K)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in f, ∀ᶠ n in atTop, ActivationApproximant (S.fuel i) (StateSpace.complexMaxwell .unit (v i)) (t i) n L K ε

/-- Fixed-k uniformity, in a fixed system. In the classical estimate the cost of
changing the row (itself, not just the change in cost) is small on the boundary
and at the center. -/
class CuspApproximation : Prop where
  stable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] (a : ComplexState A .unit Unit)
    (τ₀ : ℍ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ τ in nhds τ₀, ∀ n, dist (plume a τ n) (plume a τ₀ n) < ε
  soft [Digit] {A : Arena} [A.Fold] {m : Meter A} {k toll} (h : m.Laws k toll)
    (τ₀ : ℍ) (d ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ τ in nhds τ₀,
      ∀ (l : Level) (P : ℕ) [Alphabet l.S],
      let z := l.query P τ - l.query P τ₀
      (∀ x, ‖z x‖ ≤ ε) ∧
        ∀ (σ β R b) (v : Voyage σ β k R (l.starts b σ)),
          (∀ ζ, m.Quiet 1 (slips A v ζ) z d ε) ∧ m.Quiet 1 (receipt A v) z d ε
end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Noon
