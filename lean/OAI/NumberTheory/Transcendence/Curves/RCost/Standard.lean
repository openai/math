module

public import OAI.NumberTheory.Transcendence.Curves.RCost.Supply
public import OAI.NumberTheory.Transcendence.Curves.Taylor.SpectralKit
public import OAI.NumberTheory.Transcendence.Arith.Gauge.NF
public import OAI.NumberTheory.Transcendence.Arith.Place.Padic
public import OAI.NumberTheory.Transcendence.MumfordTate.F.FAppend

/-!
# The standard (pre-vertical) model: arithmetic output spec

Bridge between

* the short-twist geometric determinant estimate on covers over algebraic numbers
  (DetCost);
* the vertical argument, estimating changes of model at one finite place.

See paper 1 §R/§V. We work with spectral norms everywhere. Crucially, this is also
what we descend to ℚ, up to an explicitly budgeted rounding cost. In this variant
there is no need for a global integral model of the section lattice. Descent runs by
a rational-functional argument, using good models on one fixed ordinary fiber
(to prevent rounding/ramification losses at places not in a fixed bad set or dividing
the cover degree).

## Output

We give a criterion (`Changed`) on a modified norm at p. It involves dimension-uniform
bounds for the local log-determinant cost and for the spectral norm on *one* nonzero
coordinate at a time. Under this criterion the supply of short sections (`Many`)
is good enough for the jet machine (using the same criterion for probes).
All costs in `Changed` may depend arbitrarily on packet parameters, e.g. on k.

`Standard` is the assembly interface.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.RCost

open Arith Filter
open MumfordTate.L MumfordTate.F

/-- The reference gauge on sections at p. -/
def refNorm (p : ℕ) [Fact p.Prime] {L : Line ℚ} (A : Cover L) (n : ℕ)
    (x : A.W n) : ℝ :=
  A.spectral (algebraMap ℚ ℂ_[p]) x

/-- A local change-of-model criterion. -/
structure Changed {p : ℕ} [Fact p.Prime] (v : PPlace ℚ p) (defect : ℝ)
    {L : Line ℚ} {A : Cover L} {J : Type} [Fintype J] {n : ℕ}
    (g : (J → A.W n) → ℝ) : Prop where
  gauge : Gauge.IsGauge v.place g
  det {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℚ (J → A.W n)) :
    Gauge.logDet v.place g b ≤
      Gauge.logDet v.place (Gauge.copies (refNorm p A n)) b +
        defect * ((n:ℝ)+1) * A.deg
  lead (x) : x ≠ 0 →
    ∃ j, x j ≠ 0 ∧ refNorm p A n (x j) ≤ defect * g x

/-- Sections allowed as output with modified norm g at p. -/
def Adapted (p : ℕ) {L : Line ℚ} {A : Cover L} {J : Type} {n : ℕ}
    (g : (J → A.W n) → ℝ) (u : J → A) : Prop :=
  (∃ x : J → A.W n, u = (fun j => (x j).1) ∧ g x ≤ 1) ∧
  ∀ (q : ℕ) [Fact q.Prime], q ≠ p →
  ∀ j, A.spectral (algebraMap ℚ ℂ_[q]) (u j) ≤ 1

class Standard : Prop where
  gauge {p : ℕ} [Fact p.Prime] (v : PPlace ℚ p)
    {L : Line ℚ} (A : Cover L) (n : ℕ) :
    Gauge.IsGauge v.place (refNorm p A n)
  spec (B : Base) (bad : Set ℕ) (hbad : bad.Finite) (growth ρ : ℝ) (hρ : 0 < ρ) :
    ∃ H : ℝ, 1 ≤ H ∧
      ∀ (p : ℕ) [Fact p.Prime] (J : Type) [Fintype J] (defect : ℝ),
      ∀ᶠ m : ℕ in atTop,
      ∀ A : Cover B.line, A.Regular →
        (∀ q : Nat.Primes, q.val ∉ bad → GoodModel B A q.val) →
        A.deg ≤ Real.exp (growth * m) →
        ∀ n : ℕ, m ≤ n+1 →
        ∀ (g : (J → A.W n) → ℝ) (v : PPlace ℚ p),
        Changed v defect g →
        Many J ρ (H * ((n:ℝ)+1)) (n+1) (Adapted p g)

end OAI.NumberTheory.Transcendence.Curves.RCost
