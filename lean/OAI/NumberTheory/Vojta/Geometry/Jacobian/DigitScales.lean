module

public import OAI.NumberTheory.Vojta.Geometry.Jacobian.ObstructionCriterion
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Hasse
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm

/-!
# The digit-scale interface

Internal form after extracting a common exceptional polynomial and a
fixed digit format on a hypothetical unbounded set.

We choose finite-obstruction parameters such as degree, radius and
saving factors in terms of `s`, `E`, `u` and `#α`, before the number
of variables, degree of `q`, weight bound factor `K`, etc. In
contrast the obstruction *list length* can depend on those data.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction

open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Transcendence.Arith Real Filter MvPolynomial

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

/-- Prescribed factors `q` (with total degree used in the translation costs)
and weight budgets `K` for residuals. -/
structure Plan (σ α : Type) where
  q : α → MvPolynomial σ ℤ
  K : α → ℝ
  K_nn : ∀ a, 0 ≤ K a

namespace Plan
variable {σ α : Type} (g : Plan σ α)

/-- Modified charge (`r` models digit width). -/
def price (z : σ → ℤ) (r : ℝ) (a : α) (v : Place ℚ) : ℝ :=
  log (v.abv (eval z (g.q a) : ℚ)) + Gauge.arch v (r * g.K a)

/-- Point with controlled size and local savings.
Here `u` is a small positive parameter and `k` is a digit parameter. -/
structure Point (u k h : ℝ) (z : σ → ℤ) (r : ℝ) : Prop where
  floor : 1 ≤ u * h
  small : ∀ i, |(z i : ℝ)| ≤ exp (2 * h / k)
  nn : 0 ≤ r
  width : r ≤ h
  bound : ∀ i, |(z i : ℝ)| + 1 ≤ exp r
  width_deg : ∀ a, r * (g.q a).totalDegree ≤ h
  width_budget : ∀ a, r * g.K a ≤ h
  q_ne : ∀ a, eval z (g.q a) ≠ 0
  q_bound : ∀ a, ‖translate z (g.q a)‖ ≤ exp h
  saved : ∃ a : Place ℚ → α,
    (Gauge.mean fun v => g.price z r (a v) v) ≤ -(50 * u) * h

/-- Simultaneous representatives.
Low index (`< uD`) of the common `Ψ` at each target will be
converted into nonvanishing by invariant derivatives. We take the
derivatives *inside* the splitting/normalization argument rather than
before splitting (the latter would cost some prescribed exponents). -/
def Covered (s : ℕ) [NeZero s] (E u : ℝ) (pts : Set (σ → ℤ)) : Prop :=
  ∀ sel : Finset (σ → ℤ), (sel : Set (σ → ℤ)) ⊆ pts →
    ∃ᶠ T : ℕ in atTop, ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime,
      let D := T * p ^ (s - 1)
      let zw (z : σ → ℤ) (i : σ) : W p s (ZMod p) := z i
      ∃ Ψ : WP σ s (ZMod p),
        (∀ z ∈ sel, ¬ Low (wt p) (u * D) (shift (zw z) Ψ)) ∧
        ∀ a, ∃ R : WP σ s (ZMod p),
          Deg (wt p) (g.K a * D) R ∧ Deg (energy p) (E * D) R ∧
          ∀ z ∈ sel, Jet (zw z) (2 * u * D)
            (aeval (fun i => X (i, 0)) (g.q a) ^ D * R) Ψ

end Plan

/-- Contradiction to an unbounded sequence in fixed format. -/
def Obstruction : Prop :=
  ∀ {α : Type} [Fintype α] [Nontrivial α]
    (s : ℕ) [NeZero s] (E u : ℝ), 10^6 ≤ s → 0 ≤ E → 0 < u → u ≤ 1/100 →
    ∀ᶠ k : ℝ in atTop,
      ∀ {σ : Type} [Fintype σ] [Nonempty σ] (g : Plan σ α) (pts : Set (σ → ℤ)),
        g.Covered s E u pts → ∀ᶠ h : ℝ in atTop, ∀ z ∈ pts, ∀ r, ¬ g.Point u k h z r

end OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
