module

public import OAI.NumberTheory.ShaAV.Metric.API
public import OAI.NumberTheory.ShaAV.Twist.AV
public import OAI.NumberTheory.ShaAV.Smooth.Basic
public import OAI.NumberTheory.ShaAV.Poincare.Simple
public import OAI.NumberTheory.ShaAV.SF.Base
public import OAI.NumberTheory.ShaFiniteness.Twist.Approx

@[expose] public section
noncomputable section

namespace SAV

open Filter Module Real OAI.NumberTheory.RankCircuits OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.ShaFiniteness.Seed (Often)

namespace Approx

variable {X : AV} {F : Amb} {d : X.Defined F}

/-- Input hypotheses for point requests on a twist T, at a given scale and prime p. -/
structure Input (S : Finset Nat.Primes) (u : ParamV) (p : Nat.Primes) (M : ℕ)
    (T : Twist (X.auto d)) : Prop where
  clean : p ∉ S
  low : u.P ≤ log p.val
  high : log p.val ≤ 2 * u.P
  ple : p.val ≤ M
  logM : log M ≤ u.P ^ 103
  killed : T.Killed M
  hard : T.Hard (exp (u.P ^ 101))

/-- Arithmetic requirements on the field K for the output point z. -/
structure Fine (S : Finset Nat.Primes) (u : ParamV) (p : Nat.Primes)
    (T : Twist (X.auto d)) (K : Amb) [NumberField K] (z : X) : Prop where
  le : F ≤ K
  grid : ∀ τ : X, u.D • τ = 0 → X.Rat K τ
  defined : T.Defined K z
  algebraic : X.Rat alg z
  unram : Unram K p
  logdeg : log (finrank ℚ K) ≤ u.P ^ 110
  disc : rdLog K ≤ u.P ^ 900
  exc : ∀ q ∈ S, ∀ v : Pad q, localDiff K v ≤ u.L * √u.L

/-- Ordinary: low height and high-probability torsion-offset reduction.
Switch: two prescribed reductions with frequency f each. -/
def Output (S : Finset Nat.Primes) (u : ParamV) (p : Nat.Primes)
    (T : Twist (X.auto d)) : Prop :=
  (∃ (K : Amb) (_ : NumberField K) (z : X),
    Fine S u p T K z ∧ X.height z ≤ u.P ^ 2 / (u.D : ℝ)^2 ∧
    Often K (1 - (u.P ^ 200)⁻¹) (fun v : Pad p =>
      ∃ τ : X, u.D • τ = 0 ∧ X.chord (.fin v) z (T.ctr v + τ) < 1)) ∧
  (∀ τ : X, u.D • τ = 0 → ∃ (K : Amb) (_ : NumberField K) (z : X),
    Fine S u p T K z ∧ X.height z ≤ u.X ^ 20 ∧
    Often K u.f (fun v : Pad p => X.chord (.fin v) z (T.ctr v) < 1) ∧
    Often K u.f (fun v : Pad p => X.chord (.fin v) z (T.ctr v + τ) < 1))

def Requests (X : AV) : Prop :=
  ∃ F₀ : Amb, NumberField F₀ ∧
    ∀ (F : Amb) [NumberField F], F₀ ≤ F → ∀ d : X.Defined F,
    ∃ S₀, ∀ S : Finset Nat.Primes, S₀ ⊆ S →
    ∀ᶠ u in largeV X.g, ∀ p M (T : Twist (X.auto d)),
    Input S u p M T → Output S u p T

end Approx

/-- Both requests are achievable in the asymptotic regime.
Note that both thresholds F₀ (for the fixed field) and S₀ (for the exceptional
set) are prior to the beginning of the asymptotic regime, in particular
independent of the period. -/
class Approximation : Prop where
  requests (X : AV) [X.Algebraic] [X.Standard] [X.Simple] :
    Approx.Requests X

end SAV
